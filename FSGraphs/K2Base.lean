import FSGraphs.Defs
import FSGraphs.ErdosRenyi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

open Filter Real BigOperators ErdosRenyi FSGraph Classical

noncomputable section

namespace K2Base

def k2ConnProp (n : ℕ) (Y : SimpleGraph (Fin n)) : Prop :=
  Y.Connected ∧ ¬Y.IsBipartite ∧ Y ≠ ⊥

section ErdosRenyiConnectivity

def ErdosRenyiConnHypothesis (c : ℝ) : Prop :=
  Tendsto
    (fun n => gnpEventProb n ((Real.log n + c) / n)
      (fun Y : SimpleGraph (Fin n) => Y.Connected))
    atTop (nhds (exp (-exp (-c))))

end ErdosRenyiConnectivity

section AnalyticHelpers

private lemma log_le_self (x : ℝ) (hx : 0 < x) : Real.log x ≤ x := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h; linarith

private lemma p_nonneg_eventually (c : ℝ) :
    ∀ᶠ n in atTop, (0 : ℝ) ≤ (Real.log (n : ℕ) + c) / ((n : ℕ) : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp (-c)) + 1)]
    with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply div_nonneg _ hn0.le
  have hge : (n : ℝ) ≥ Real.exp (-c) := by
    calc (n : ℝ) ≥ (Nat.ceil (Real.exp (-c)) : ℝ) := by
          exact_mod_cast (Nat.le_add_right _ 1).trans hn
    _ ≥ Real.exp (-c) := Nat.le_ceil _
  have : Real.log (n : ℝ) ≥ -c := by
    rw [ge_iff_le, ← Real.log_exp (-c)]
    exact Real.log_le_log (Real.exp_pos _) hge
  linarith

private lemma p_le_one_eventually (c : ℝ) :
    ∀ᶠ n in atTop, (Real.log (n : ℕ) + c) / ((n : ℕ) : ℝ) ≤ 1 := by
  have key : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + c) / (n : ℝ)) atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      ((Real.isLittleO_log_id_atTop).comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
    have hinv : Tendsto (fun n : ℕ => c / ((n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)⁻¹) atTop (nhds (c * 0)) :=
        tendsto_inv_atTop_nhds_zero_nat.const_mul c
      rw [mul_zero] at h1
      exact h1.congr (fun n => by rw [div_eq_mul_inv])
    have heq : (fun n : ℕ => (Real.log (n : ℝ) + c) / (n : ℝ)) =
        (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) + c / (n : ℝ)) := funext fun n => by ring
    rw [heq, show (0 : ℝ) = 0 + 0 from by ring]
    exact hlog.add hinv
  exact key.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))

private lemma p_bounds_eventually (c : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ (Real.log (n : ℕ) + c) / ((n : ℕ) : ℝ) ∧
      (Real.log (n : ℕ) + c) / ((n : ℕ) : ℝ) ≤ 1 := by
  filter_upwards [p_nonneg_eventually c, p_le_one_eventually c] with n h1 h2
  exact ⟨h1, h2⟩

end AnalyticHelpers

section NonBipartiteWhp

private def bipG (n : ℕ) (f : Fin n → Fin 2) : SimpleGraph (Fin n) where
  Adj u v := f u ≠ f v ∧ u ≠ v
  symm u v h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun {v} h => h.2 rfl⟩

private lemma even_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (k - 1), by rw [hm]; ring⟩
  · have : k - 1 = 2 * m := by omega
    exact ⟨k * m, by rw [this]; ring⟩

private lemma mono_edge_bound (n k : ℕ) (hk : k ≤ n) :
    k * (k - 1) / 2 + (n - k) * (n - k - 1) / 2 ≥ n * (n - 2) / 4 := by
  have d1 : k * (k - 1) / 2 * 2 = k * (k - 1) := Nat.div_mul_cancel (even_mul_pred k)
  have d2 : (n - k) * (n - k - 1) / 2 * 2 = (n - k) * (n - k - 1) :=
    Nat.div_mul_cancel (even_mul_pred (n - k))
  have h4 : 4 * (k * (k - 1) / 2 + (n - k) * (n - k - 1) / 2) =
    2 * (k * (k - 1)) + 2 * ((n - k) * (n - k - 1)) := by omega
  suffices hsuff : 2 * (k * (k - 1)) + 2 * ((n - k) * (n - k - 1)) ≥ n * (n - 2) by omega
  by_cases hk0 : k = 0
  · subst hk0; simp only [zero_mul, Nat.zero_sub, Nat.sub_zero, ge_iff_le, zero_add]
    by_cases hn2 : 2 ≤ n
    · have c1 : (↑(n - 1) : ℤ) = ↑n - 1 := by omega
      have c2 : (↑(n - 2) : ℤ) = ↑n - 2 := by omega
      suffices h : (2 * (↑n * (↑n - 1)) : ℤ) ≥ ↑n * (↑n - 2) by
        zify at *; rw [c1, c2] at *; linarith
      nlinarith [show (0 : ℤ) ≤ n from by omega]
    · have hn0 : n = 0 ∨ n = 1 := by omega
      rcases hn0 with rfl | rfl <;> simp
  · by_cases hkn : k = n
    · subst hkn; simp only [Nat.sub_self, zero_mul, add_zero, ge_iff_le]
      by_cases hk2 : 2 ≤ k
      · have c1 : (↑(k - 1) : ℤ) = ↑k - 1 := by omega
        have c2 : (↑(k - 2) : ℤ) = ↑k - 2 := by omega
        suffices h : (2 * (↑k * (↑k - 1)) : ℤ) ≥ ↑k * (↑k - 2) by
          zify at *; rw [c1, c2] at *; linarith
        nlinarith [show (0 : ℤ) ≤ k from by omega]
      · have : k = 1 := by omega
        subst this; simp only [Nat.reduceMul, Nat.reduceDiv, ge_iff_le, Nat.reduceSub]; omega
    · have hk1 : 1 ≤ k := by omega
      have hkn' : k < n := by omega
      have c1 : (↑(k - 1) : ℤ) = ↑k - 1 := by omega
      have c2 : (↑(n - k - 1) : ℤ) = ↑n - ↑k - 1 := by omega
      have c3 : (↑(n - 2) : ℤ) = ↑n - 2 := by omega
      have c4 : (↑(n - k) : ℤ) = ↑n - ↑k := by omega
      suffices h : (2 * (↑k * (↑k - 1)) + 2 * ((↑n - ↑k) * (↑n - ↑k - 1)) : ℤ) ≥
          ↑n * (↑n - 2) by
        zify at *; rw [c1, c2, c3, c4] at *; linarith
      nlinarith [sq_nonneg ((2 : ℤ) * k - n)]

private lemma compl_edge_bound (n : ℕ) (f : Fin n → Fin 2) (hn : 4 ≤ n) :
    (bipG n f)ᶜ.edgeFinset.card ≥ n * (n - 2) / 4 := by
  set k := (Finset.univ.filter (fun v : Fin n => f v = 0)).card with hk_def
  have hk_le : k ≤ n := by
    rw [hk_def]; exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_fin])
  have hcsize : (Finset.univ.filter (fun v : Fin n => f v = 1)).card = n - k := by
    have hunion : Finset.univ.filter (fun v : Fin n => f v = 0) ∪
        Finset.univ.filter (fun v : Fin n => f v = 1) = Finset.univ := by
      ext v; simp; omega
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => f v = 0))
        (Finset.univ.filter (fun v : Fin n => f v = 1)) := by
      rw [Finset.disjoint_filter]
      intro v _ h0 h1; omega
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at this; omega
  have htotal := edgeFinset_compl_card n (bipG n f)
  have hN := numEdges_eq n
  have hbip_le : (bipG n f).edgeFinset.card ≤ k * (n - k) := by
    let A := Finset.univ.filter (fun v : Fin n => f v = 0)
    let B := Finset.univ.filter (fun v : Fin n => f v = 1)
    have hbip : (bipG n f).IsBipartiteWith (↑A : Set (Fin n)) (↑B : Set (Fin n)) := by
      constructor
      · rw [Set.disjoint_left]; intro v hv1 hv2
        simp [A, B, Finset.mem_coe, Finset.mem_filter] at hv1 hv2; omega
      · intro u v ⟨hfne, _⟩
        simp only [A, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hu : f u = 0 ∨ f u = 1 := by omega
        have hv : f v = 0 ∨ f v = 1 := by omega
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
    calc (bipG n f).edgeFinset.card
        = ∑ v ∈ A, (bipG n f).degree v :=
          (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip).symm
      _ ≤ ∑ _ ∈ A, B.card := by
          apply Finset.sum_le_sum; intro v hv
          exact SimpleGraph.isBipartiteWith_degree_le hbip
            (Finset.mem_coe.mpr hv)
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = k * (n - k) := by rw [hcsize]
  have hmono := mono_edge_bound n k hk_le
  unfold numEdges at htotal
  have d1 : k * (k - 1) / 2 * 2 = k * (k - 1) := Nat.div_mul_cancel (even_mul_pred k)
  have d2 : (n - k) * (n - k - 1) / 2 * 2 = (n - k) * (n - k - 1) :=
    Nat.div_mul_cancel (even_mul_pred (n - k))
  have d3 : n * (n - 1) / 2 * 2 = n * (n - 1) := Nat.div_mul_cancel (even_mul_pred n)
  have hident : n * (n - 1) / 2 = k * (n - k) + k * (k - 1) / 2 + (n - k) * (n - k - 1) / 2 := by
    suffices h : (n * (n - 1) / 2) * 2 =
        (k * (n - k) + k * (k - 1) / 2 + (n - k) * (n - k - 1) / 2) * 2 by omega
    rw [d3, Nat.add_mul, Nat.add_mul, d1, d2]
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hkn : k = n
      · simp [hkn]
      · have hk1 : 1 ≤ k := by omega
        have hnk1 : 1 ≤ n - k := by omega
        have hn1 : 1 ≤ n := by omega
        zify [hk1, hnk1, hk_le, hn1]
        ring
  rw [show (edgeFin n).card = numEdges n from rfl, hN] at htotal
  omega

private lemma fes_ef (n : ℕ) (S : Finset (Sym2 (Fin n))) (hS : ∀ e ∈ S, ¬Sym2.IsDiag e) :
    (fromEdgeSubset n S).edgeFinset = S := by
  ext e; refine Sym2.ind (fun a b => ?_) e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, fromEdgeSubset]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, fun heq =>
    (hS _ h) (by rw [Sym2.isDiag_iff_proj_eq]; simp [heq])⟩⟩

private lemma fes_inv (n : ℕ) (G : SimpleGraph (Fin n)) :
    fromEdgeSubset n G.edgeFinset = G := by
  ext v w; simp only [fromEdgeSubset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, G.ne_of_adj h⟩⟩

private lemma gnpEP_sub (n : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) :
    gnpEventProb n p (fun G => G ≤ H) = (1 - p) ^ Hᶜ.edgeFinset.card := by
  simp only [gnpEventProb, gnpProb]
  rw [show (∑ G : SimpleGraph (Fin n),
      if G ≤ H then p ^ G.edgeFinset.card *
        (1 - p) ^ (numEdges n - G.edgeFinset.card) else 0) =
    ∑ G ∈ Finset.univ.filter (· ≤ H),
      p ^ G.edgeFinset.card *
        (1 - p) ^ (numEdges n - G.edgeFinset.card) from by
    simp [Finset.sum_filter]]
  rw [show (∑ G ∈ Finset.univ.filter (· ≤ H),
      p ^ G.edgeFinset.card *
        (1 - p) ^ (numEdges n - G.edgeFinset.card)) =
    ∑ S ∈ H.edgeFinset.powerset,
      p ^ S.card * (1 - p) ^ (numEdges n - S.card) from by
    apply Finset.sum_bij (fun G _ => G.edgeFinset)
    · intro G hG
      exact Finset.mem_powerset.mpr
        (SimpleGraph.edgeFinset_subset_edgeFinset.mpr
          (Finset.mem_filter.mp hG).2)
    · intro G₁ _ G₂ _ heq
      rw [← fes_inv n G₁, ← fes_inv n G₂, heq]
    · intro S hS
      have hSsub := Finset.mem_powerset.mp hS
      have hnd : ∀ e ∈ S, ¬Sym2.IsDiag e := fun e he =>
        H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hSsub he))
      exact ⟨fromEdgeSubset n S,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj =>
          SimpleGraph.mem_edgeFinset.mp (hSsub hadj.1)⟩,
        fes_ef n S hnd⟩
    · intro G _; rfl]
  have hcard := edgeFinset_compl_card n H
  have step1 : (∑ S ∈ H.edgeFinset.powerset,
      p ^ S.card * (1 - p) ^ (numEdges n - S.card)) =
    (1 - p) ^ Hᶜ.edgeFinset.card *
      ∑ S ∈ H.edgeFinset.powerset,
        p ^ S.card * (1 - p) ^ (H.edgeFinset.card - S.card) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S hS
    have hle : S.card ≤ H.edgeFinset.card :=
      Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [show numEdges n - S.card =
      Hᶜ.edgeFinset.card + (H.edgeFinset.card - S.card) from by omega,
      pow_add]; ring
  rw [step1]
  have step2 : (∑ S ∈ H.edgeFinset.powerset,
      p ^ S.card * (1 - p) ^ (H.edgeFinset.card - S.card)) = 1 := by
    have h1 := Finset.prod_add
      (fun _ : Sym2 (Fin n) => p) (fun _ => 1 - p) H.edgeFinset
    simp only [Finset.prod_const, add_sub_cancel, one_pow] at h1
    linarith [Finset.sum_congr rfl (fun S (hS : S ∈ H.edgeFinset.powerset) =>
      show p ^ S.card * (1 - p) ^ (H.edgeFinset \ S).card =
        p ^ S.card * (1 - p) ^ (H.edgeFinset.card - S.card) from by
      congr 1; congr 1;
      exact Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS))]
  rw [step2, mul_one]

lemma gnpEventProb_bipartite_le (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 4 ≤ n) :
    gnpEventProb n p (fun Y : SimpleGraph (Fin n) => Y.IsBipartite) ≤
      2^n * (1-p)^(n*(n-2)/4) := by
  calc gnpEventProb n p (fun Y => Y.IsBipartite)
      ≤ gnpEventProb n p
          (fun G => ∃ f : Fin n → Fin 2, G ≤ bipG n f) := by
        apply gnpEventProb_mono n p hp0 hp1; intro G ⟨c⟩
        exact ⟨c, fun u v hadj => ⟨c.valid hadj, G.ne_of_adj hadj⟩⟩
    _ ≤ ∑ f : Fin n → Fin 2,
          gnpEventProb n p (fun G => G ≤ bipG n f) :=
        gnpEventProb_union_bound n p hp0 hp1 _
    _ ≤ ∑ _ : Fin n → Fin 2, (1-p)^(n*(n-2)/4) := by
        apply Finset.sum_le_sum; intro f _
        rw [gnpEP_sub]
        exact pow_le_pow_of_le_one (by linarith) (by linarith)
          (compl_edge_bound n f hn)
    _ = 2^n * (1-p)^(n*(n-2)/4) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [Fintype.card_fin]

private lemma exp_neg_nat_tendsto : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (nhds 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private lemma exp_bound_to_zero (c : ℝ) :
    Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log 2 -
      ((n : ℝ) - 2) * (Real.log (n : ℝ) + c) / 4)) atTop (nhds 0) := by
  apply squeeze_zero' (g := fun n : ℕ => Real.exp (-(n : ℝ)))
  · filter_upwards with n; exact (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop
      (max 4 (Nat.ceil (Real.exp (8 * (Real.log 2 + 1) + |c| + 1)) + 1))] with n hn
    apply Real.exp_le_exp.mpr
    have hn4 : (4 : ℕ) ≤ n := le_of_max_le_left hn
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hnN : (n : ℝ) ≥ Real.exp (8 * (Real.log 2 + 1) + |c| + 1) := by
      calc (n : ℝ) ≥ (Nat.ceil (Real.exp (8 * (Real.log 2 + 1) + |c| + 1)) : ℝ) := by
            exact_mod_cast (Nat.le_add_right _ 1).trans (le_of_max_le_right hn)
        _ ≥ Real.exp (8 * (Real.log 2 + 1) + |c| + 1) := Nat.le_ceil _
    have hL : Real.log (n : ℝ) ≥ 8 * (Real.log 2 + 1) + |c| + 1 := by
      rwa [ge_iff_le, ← Real.log_exp (8 * (Real.log 2 + 1) + |c| + 1),
        Real.log_le_log_iff (Real.exp_pos _) (by positivity)]
    have hLn : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.add_one_le_exp (Real.log (n : ℝ)),
        Real.exp_log (show (0:ℝ) < n by positivity)]
    have hcn : c ≤ (n : ℝ) := by
      have h1 := le_abs_self c
      have h2 : |c| ≤ Real.log (n : ℝ) := by linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
      linarith
    have hLc : Real.log (n : ℝ) + c ≥ 8 * (Real.log 2 + 1) + 1 := by
      linarith [neg_abs_le c]
    change (n : ℝ) * Real.log 2 - ((n : ℝ) - 2) * (Real.log (n : ℝ) + c) / 4 ≤ -(n : ℝ)
    suffices h : 4 * (n : ℝ) * (Real.log 2 + 1) ≤
        ((n : ℝ) - 2) * (Real.log (n : ℝ) + c) by linarith
    have h1 : (n : ℝ) * (Real.log (n : ℝ) + c) ≥ (n : ℝ) * (8 * (Real.log 2 + 1) + 1) :=
      mul_le_mul_of_nonneg_left hLc.le (by linarith)
    have h2 : 2 * (Real.log (n : ℝ) + c) ≤ 4 * (n : ℝ) := by linarith
    have h3 : ((n : ℝ) - 2) * (Real.log (n : ℝ) + c) =
        (n : ℝ) * (Real.log (n : ℝ) + c) - 2 * (Real.log (n : ℝ) + c) := by ring
    nlinarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  · exact exp_neg_nat_tendsto

lemma one_sub_pow_le_exp (x : ℝ) (m : ℕ) (hx : x ≤ 1) :
    (1 - x)^m ≤ Real.exp (-(x * m)) := by
  calc (1 - x)^m ≤ (Real.exp (-x))^m :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) m
    _ = Real.exp (-(x * m)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma nat_div_real_lb (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [sub_le_iff_le_add, div_le_iff₀ hb', add_mul, one_mul]
  have h1 : (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Nat.div_add_mod a b
  have h2 : ((a % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast Nat.mod_lt a hb
  nlinarith

private lemma nat_sub_cast (n : ℕ) (hn : 2 ≤ n) :
    ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
  linarith [show ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) from by exact_mod_cast Nat.sub_add_cancel hn]

private lemma two_pow_eq_exp (n : ℕ) : (2:ℝ)^n = Real.exp ((n : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast 2 n, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm]

private lemma p_tendsto_zero (c : ℝ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) + c) / (n : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    ((Real.isLittleO_log_id_atTop).comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  have hinv : Tendsto (fun n : ℕ => c / ((n : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)⁻¹) atTop (nhds (c * 0)) :=
      tendsto_inv_atTop_nhds_zero_nat.const_mul c
    rw [mul_zero] at h1
    exact h1.congr (fun n => by rw [div_eq_mul_inv])
  exact (funext fun n => by ring : (fun n : ℕ => (Real.log (n : ℝ) + c) / (n : ℝ)) =
    (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) + c / (n : ℝ))) ▸
    (show (0 : ℝ) = 0 + 0 from by ring) ▸ hlog.add hinv

lemma bipartite_bound_atTop (c : ℝ) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * (1 - (Real.log n + c) / n)^(n*(n-2)/4))
      atTop (nhds 0) := by
  apply squeeze_zero'
  · filter_upwards [p_le_one_eventually c] with n hp1
    exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  · filter_upwards [Filter.eventually_ge_atTop 4, p_le_one_eventually c,
      p_nonneg_eventually c] with n hn4 hp1 hp0
    set p := (Real.log n + c) / n with hp_def
    set M := n * (n - 2) / 4 with hM_def
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hMlb : (M : ℝ) ≥ (n : ℝ) * ((n : ℝ) - 2) / 4 - 1 := by
      rw [← nat_sub_cast n hn2, ← Nat.cast_mul]
      exact (nat_div_real_lb (n * (n-2)) 4 (by norm_num)).ge
    calc (2:ℝ)^n * (1 - p)^M
        ≤ Real.exp ((n : ℝ) * Real.log 2) * Real.exp (-(p * M)) := by
          rw [two_pow_eq_exp]; exact mul_le_mul_of_nonneg_left
            (one_sub_pow_le_exp p M hp1) (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * Real.log 2 - p * (M : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((n : ℝ) * Real.log 2 -
            ((n : ℝ) - 2) * (Real.log n + c) / 4 + p) := by
          apply Real.exp_le_exp.mpr
          have : p * (M : ℝ) ≥ p * ((n : ℝ) * ((n : ℝ) - 2) / 4 - 1) := by
            exact mul_le_mul_of_nonneg_left hMlb hp0
          have : p * ((n : ℝ) * ((n : ℝ) - 2) / 4 - 1) =
            (n : ℝ) * ((n : ℝ) - 2) / 4 * p - p := by ring
          have hp_eq : (n : ℝ) * ((n : ℝ) - 2) / 4 * p =
            ((n : ℝ) - 2) * (Real.log n + c) / 4 := by
            rw [hp_def]; field_simp
          nlinarith
      _ = Real.exp ((n : ℝ) * Real.log 2 -
            ((n : ℝ) - 2) * (Real.log n + c) / 4) * Real.exp p := by
          rw [Real.exp_add]
  · rw [show (0 : ℝ) = 0 * Real.exp 0 from by simp]
    exact (exp_bound_to_zero c).mul
      (Tendsto.rexp (p_tendsto_zero c))

private lemma gnp_not_bipartite_whp (c : ℝ) :
    Tendsto
      (fun n => gnpEventProb n ((Real.log n + c) / n)
        (fun Y : SimpleGraph (Fin n) => Y.Connected ∧ Y.IsBipartite))
      atTop (nhds 0) := by
  apply squeeze_zero'
  · filter_upwards [p_nonneg_eventually c, p_le_one_eventually c] with n hp0 hp1
    exact gnpEventProb_nonneg n _ hp0 hp1 _
  · filter_upwards [p_nonneg_eventually c, p_le_one_eventually c,
      Filter.eventually_ge_atTop 4] with n hp0 hp1 hn4
    calc gnpEventProb n _ (fun Y => Y.Connected ∧ Y.IsBipartite)
        ≤ gnpEventProb n _ (fun Y => Y.IsBipartite) :=
          gnpEventProb_mono n _ hp0 hp1 _ _ (fun G ⟨_, h⟩ => h)
      _ ≤ 2^n * (1 - (Real.log n + c) / n)^(n*(n-2)/4) :=
          gnpEventProb_bipartite_le n _ hp0 hp1 hn4
  · exact bipartite_bound_atTop c

end NonBipartiteWhp

section NontrivialWhp

private lemma gnp_nonempty_whp (c : ℝ) :
    Tendsto
      (fun n => gnpEventProb n ((Real.log n + c) / n)
        (fun Y : SimpleGraph (Fin n) => Y.Connected ∧ Y = ⊥))
      atTop (nhds 0) := by
  have heq : ∀ᶠ n in atTop, gnpEventProb n ((Real.log n + c) / n)
      (fun Y : SimpleGraph (Fin n) => Y.Connected ∧ Y = ⊥) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    unfold gnpEventProb
    apply Finset.sum_eq_zero; intro G _
    simp only [ite_eq_right_iff]
    intro ⟨hc, he⟩; subst he; exact absurd hc SimpleGraph.not_connected_bot
  exact tendsto_nhds_of_eventually_eq heq

end NontrivialWhp

section MainProof

private lemma k2ConnProp_eq_diff (n : ℕ) (Y : SimpleGraph (Fin n)) :
    k2ConnProp n Y ↔
      (Y.Connected ∧ ¬(Y.Connected ∧ Y.IsBipartite) ∧ ¬(Y.Connected ∧ Y = ⊥)) := by
  simp only [k2ConnProp]
  tauto

private lemma gnpEventProb_connected_decomp (n : ℕ) (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hn : 2 ≤ n) :
    gnpEventProb n p (fun Y => Y.Connected) =
    gnpEventProb n p (k2ConnProp n) +
    gnpEventProb n p (fun Y => Y.Connected ∧ Y.IsBipartite) +
    gnpEventProb n p (fun Y => Y.Connected ∧ Y = ⊥) := by
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hbot : ∀ Y : SimpleGraph (Fin n), ¬(Y.Connected ∧ Y = ⊥) := by
    intro Y ⟨hc, he⟩; subst he; exact SimpleGraph.not_connected_bot hc
  have hterm3 : gnpEventProb n p (fun Y => Y.Connected ∧ Y = ⊥) = 0 := by
    unfold gnpEventProb
    apply Finset.sum_eq_zero; intro G _
    simp only [ite_eq_right_iff]; intro h; exact absurd h (hbot G)
  rw [hterm3, add_zero]
  unfold gnpEventProb gnpProb
  rw [← Finset.sum_add_distrib]
  congr 1; ext G
  simp only [k2ConnProp]
  by_cases hc : G.Connected
  · have hne : G ≠ ⊥ := fun he => hbot G ⟨hc, he⟩
    by_cases hb : G.IsBipartite <;> simp [hc, hb, hne]
  · by_cases hb : G.IsBipartite <;> simp [hc, hb]

theorem k2_critical (c : ℝ) (hconn : ErdosRenyiConnHypothesis c) :
    Tendsto
      (fun n => gnpEventProb n ((Real.log n + c) / n) (k2ConnProp n))
      atTop
      (nhds (exp (-exp (-c)))) := by
  have hbip := gnp_not_bipartite_whp c
  have hemp := gnp_nonempty_whp c
  rw [show exp (-exp (-c)) = exp (-exp (-c)) - 0 - 0 from by ring]
  apply Filter.Tendsto.congr' _ ((hconn.sub hbip).sub hemp)
  filter_upwards [Filter.eventually_ge_atTop 2, p_bounds_eventually c] with n hn2 ⟨hp0, hp1⟩
  have hd := gnpEventProb_connected_decomp n _ hp0 hp1 hn2
  linarith

end MainProof

end K2Base

end
