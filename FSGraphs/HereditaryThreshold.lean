import FSGraphs.Defs
import FSGraphs.ForbiddenBipartite
import FSGraphs.ErdosRenyi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Order.Basic

open Filter Real BigOperators ErdosRenyi FSGraph Nat Classical Asymptotics

noncomputable section

namespace HereditaryThreshold

def heredConnProp (m : ℕ) (n : ℕ) (Y : SimpleGraph (Fin n)) : Prop :=
  IsHeredConn Y m

section AsymptoticLemmas

theorem choose_over_pow_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ => (n.choose m : ℝ) / (n : ℝ) ^ m) atTop (nhds (1 / (m ! : ℝ))) := by
  have heq : IsEquivalent atTop
      (fun n : ℕ => (n.choose m : ℝ) / (n : ℝ) ^ m)
      (fun n : ℕ => (n : ℝ) ^ m / (m ! : ℝ) / (n : ℝ) ^ m) :=
    (isEquivalent_choose m).div IsEquivalent.refl
  have simp_rhs : (fun n : ℕ => (n : ℝ) ^ m / (m ! : ℝ) / (n : ℝ) ^ m) =ᶠ[atTop]
      (fun _ : ℕ => 1 / (m ! : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  exact (heq.congr_right simp_rhs).symm.tendsto_nhds tendsto_const_nhds

theorem factorial_relation (m : ℕ) (hm : 1 ≤ m) (c : ℝ) :
    c ^ (m - 1) / ((m - 1)! : ℝ) = ↑m * c ^ (m - 1) / (m ! : ℝ) := by
  have hm1 : m = (m - 1) + 1 := by omega
  conv_rhs => rw [hm1, Nat.factorial_succ]
  push_cast
  have : ((m - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  field_simp

theorem q_tendsto_zero (m : ℕ) (hm : 3 ≤ m) (c : ℝ) :
    Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) atTop (nhds 0) := by
  have hm_cast : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hexp_pos : (0 : ℝ) < (m : ℝ) / ((m : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(m : ℝ) / (m - 1))) atTop (nhds 0) := by
    rw [show -(m : ℝ) / ((m : ℝ) - 1) = -(↑m / (↑m - 1)) from by ring]
    exact (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  rw [show (0 : ℝ) = c * 0 from by ring]
  exact htend.const_mul c

theorem choose_mul_identity (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    n * (n - 1).choose (m - 1) = m * n.choose m := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
  rw [show n - 1 + 1 = n from by omega, show m - 1 + 1 = m from by omega] at h
  linarith

end AsymptoticLemmas

section ExpectedCounts

def expKBipCount (n : ℕ) (q : ℝ) (a m : ℕ) : ℝ :=
  (n.choose m : ℝ) * (m.choose a : ℝ) * q ^ (a * (m - a))

theorem expKBipCount_star (m : ℕ) (hm : 3 ≤ m) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) 1 m)
    atTop (nhds (c ^ (m - 1) / (m - 1)!)) := by
  have h_simp : ∀ n : ℕ, n ≥ m → expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / ((m : ℝ) - 1))) 1 m = (n ! / (m ! * (n - m) !)) * (m ! / (1 ! * (m - 1) !)) * c ^ (m - 1) * (n : ℝ) ^ (-(m * (m - 1) : ℝ) / ((m : ℝ) - 1)) := by
    intro n hn; unfold expKBipCount; rcases m with ( _ | _ | m ) <;> simp_all +decide [ Nat.factorial ] ; ring;
    rw [ Nat.cast_choose ] <;> try linarith;
    field_simp;
    rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by positivity ), ← Real.rpow_add ( by norm_cast; linarith ) ] ; ring; norm_num [ Nat.add_comm 2, Nat.factorial_succ ] ; ring;
  have h_simp' : ∀ n : ℕ, n ≥ m → expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / ((m : ℝ) - 1))) 1 m = (c ^ (m - 1) / (m - 1)!) * (∏ i ∈ Finset.range m, (1 - i / (n : ℝ))) := by
    intro n hn
    rw [h_simp n hn]
    field_simp [Nat.factorial_ne_zero];
    have h_prod : ∏ i ∈ Finset.range m, (1 - i / (n : ℝ)) = (Nat.descFactorial n m : ℝ) / (n ^ m) := by
      rw [ Finset.prod_congr rfl fun i hi => one_sub_div ( by norm_cast; linarith [ Finset.mem_range.mp hi ] ) ] ; norm_num [ Nat.descFactorial_eq_prod_range ] ; ring;
      rw [ mul_comm, Finset.prod_congr rfl fun x hx => Nat.cast_sub <| by linarith [ Finset.mem_range.mp hx ] ];
    rw [ h_prod, Nat.descFactorial_eq_factorial_mul_choose ] ; ring;
    rw [ Nat.cast_mul, Nat.cast_choose ] <;> try linarith;
    field_simp [mul_comm, mul_assoc, mul_left_comm];
    rw [ show ( m : ℝ ) * ( 1 - m ) / ( -1 + m ) = -m by rw [ div_eq_iff ] <;> nlinarith [ show ( m : ℝ ) ≥ 3 by norm_cast ] ] ; norm_cast ; norm_num;
  rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_ge_atTop m ] with n hn; rw [ h_simp' n hn ] ) ] ; exact le_trans ( tendsto_const_nhds.mul <| tendsto_finset_prod _ fun i hi => tendsto_const_nhds.sub <| tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop ) <| by norm_num;

theorem expKBipCount_nonstar_vanish (m : ℕ) (hm : 3 ≤ m) (a : ℕ)
    (ha1 : 2 ≤ a) (ha2 : a ≤ m - 2) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) a m)
    atTop (nhds 0) := by
  unfold expKBipCount
  have h_bound : ∀ n : ℕ, (Nat.choose n m : ℝ) ≤ (n ^ m) / (Nat.factorial m) :=
    fun n => choose_le_pow_div m n
  have h_simplified : Tendsto (fun n : ℕ => (n ^ m / (Nat.factorial m)) * (Nat.choose m a) * (c ^ (a * (m - a)) * n ^ (-m * a * (m - a) / (m - 1) : ℝ))) atTop (nhds 0) := by
    suffices h_combined : Tendsto (fun n : ℕ => (n : ℝ) ^ (m - m * a * (m - a) / (m - 1) : ℝ) * (Nat.choose m a) * (c ^ (a * (m - a)) / (Nat.factorial m))) atTop (nhds 0) by
      refine h_combined.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show (m : ℝ) - m * a * (m - a) / (m - 1) = m + (-m * a * (m - a) / (m - 1)) by ring, rpow_add (by positivity), rpow_natCast]; ring
    have h_exp_neg : (m : ℝ) - m * a * (m - a) / (m - 1) < 0 := by
      rw [sub_div', div_lt_iff₀] <;> try nlinarith [(by norm_cast : (3 : ℝ) ≤ m)]
      nlinarith only [show (m : ℝ) ≥ 3 by norm_cast, show (a : ℝ) ≥ 2 by norm_cast, show (a : ℝ) ≤ m - 2 by exact le_tsub_of_add_le_left (by norm_cast; omega), mul_le_mul_of_nonneg_left (show (a : ℝ) ≥ 2 by norm_cast) (show (0 : ℝ) ≤ m by positivity)]
    simpa using Tendsto.mul (Tendsto.mul (tendsto_rpow_neg_atTop (neg_pos.mpr h_exp_neg) |>.comp tendsto_natCast_atTop_atTop) tendsto_const_nhds) tendsto_const_nhds
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h_simplified
  · positivity
  · gcongr
    · exact h_bound n
    · rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]; ring_nf; norm_num
      rw [Nat.cast_sub (by omega)]; ring_nf; norm_num

end ExpectedCounts

section PoissonConvergence

def degreeCount (n : ℕ) (q : ℝ) (d : ℕ) : ℝ :=
  (n : ℝ) * ((n - 1).choose d : ℝ) * q ^ d * (1 - q) ^ (n - 1 - d)

theorem degreeCount_eq_expKBip_mul (n m : ℕ) (q : ℝ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    degreeCount n q (m - 1) = expKBipCount n q 1 m * (1 - q) ^ (n - m) := by
  unfold degreeCount expKBipCount
  have hid : (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) = (m : ℝ) * (n.choose m : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [show n - 1 + 1 = n from by omega, show m - 1 + 1 = m from by omega] at h
    exact_mod_cast (show n * (n - 1).choose (m - 1) = m * n.choose m by linarith)
  rw [show 1 * (m - 1) = m - 1 from Nat.one_mul _, Nat.choose_one_right,
      show n - 1 - (m - 1) = n - m from by omega, hid]; ring

theorem degreeCount_critical (m : ℕ) (hm : 3 ≤ m) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      degreeCount n (c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) (m - 1))
    atTop (nhds (c ^ (m - 1) / (m - 1)!)) := by
  have hstar := expKBipCount_star m hm c hc
  have hpow : Tendsto (fun n : ℕ =>
      (1 - c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) ^ (n - m)) atTop (nhds 1) := by
    have hm_cast' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hm1_pos' : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hq_pos' : (0 : ℝ) < (m : ℝ) / ((m : ℝ) - 1) := div_pos (by linarith) hm1_pos'
    have hq_tend' : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) atTop (nhds 0) := by
      rw [show -(m : ℝ) / ((m : ℝ) - 1) = -(↑m / (↑m - 1)) from by ring,
          show (0 : ℝ) = c * 0 from by ring]
      exact ((tendsto_rpow_neg_atTop hq_pos').comp tendsto_natCast_atTop_atTop).const_mul c
    have hnq_tend : Tendsto (fun n : ℕ => ↑n * (-c * (n : ℝ) ^ (-(m : ℝ) / (m - 1)))) atTop (nhds 0) := by
      have h1p : (0 : ℝ) < 1 / ((m : ℝ) - 1) := div_pos one_pos hm1_pos'
      have key : ∀ n : ℕ, 0 < n → ↑n * (-c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) =
          -(c * (n : ℝ) ^ (-(1 / ((m : ℝ) - 1)))) := by
        intro n hn
        rw [show -(1 / ((m : ℝ) - 1)) = 1 + -(m : ℝ) / ((m : ℝ) - 1) from by
          field_simp; linarith]
        rw [rpow_add (by exact_mod_cast hn : (0 : ℝ) < n), rpow_one]; ring
      have : Tendsto (fun n : ℕ => -(c * (n : ℝ) ^ (-(1 / ((m : ℝ) - 1))))) atTop (nhds 0) := by
        rw [show (0 : ℝ) = -(c * 0) from by ring]
        exact (((tendsto_rpow_neg_atTop h1p).comp tendsto_natCast_atTop_atTop).const_mul c).neg
      exact this.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn; exact (key n hn).symm)
    have h_exp : Tendsto (fun n : ℕ => (1 - c * (n : ℝ) ^ (-(m : ℝ) / (m - 1))) ^ n) atTop (nhds 1) := by
      have := Real.tendsto_one_add_pow_exp_of_tendsto hnq_tend
      simp only [exp_zero] at this
      exact this.congr (fun n => by ring_nf)
    have hq_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ c * (n : ℝ) ^ (-(m : ℝ) / (m - 1)) ∧
        c * (n : ℝ) ^ (-(m : ℝ) / (m - 1)) < 1 := by
      filter_upwards [hq_tend'.eventually (gt_mem_nhds one_pos)] with n hn
      exact ⟨mul_nonneg hc.le (rpow_nonneg (Nat.cast_nonneg n) _), hn⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h_exp tendsto_const_nhds
    · filter_upwards [hq_nn] with n ⟨hnn, hlt⟩
      exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n m)
    · filter_upwards [hq_nn] with n ⟨hnn, _⟩
      exact pow_le_one₀ (by linarith) (by linarith)
  rw [show c ^ (m - 1) / ((m - 1)! : ℝ) = c ^ (m - 1) / ((m - 1)! : ℝ) * 1 from by ring]
  have hmul := hstar.mul hpow
  apply hmul.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (degreeCount_eq_expKBip_mul n m _ (by omega) hn).symm

end PoissonConvergence

section FirstMomentBound

private def ABPair (n a b : ℕ) :=
  { p : Finset (Fin n) × Finset (Fin n) // p.1.card = a ∧ p.2.card = b ∧ Disjoint p.1 p.2 }

private instance : Fintype (ABPair n a b) :=
  Subtype.fintype _

private def abPairPred (n a b : ℕ) (p : ABPair n a b) : SimpleGraph (Fin n) → Prop :=
  fun G => ∀ x ∈ p.1.1, ∀ y ∈ p.1.2, Gᶜ.Adj x y

private lemma hasKBip_iff_exists_abPair (G : SimpleGraph (Fin n)) (a b : ℕ) :
    HasKBip Gᶜ a b ↔ ∃ p : ABPair n a b, abPairPred n a b p G := by
  constructor
  · rintro ⟨A, B, hA, hB, hd, hadj⟩
    exact ⟨⟨(A, B), hA, hB, hd⟩, hadj⟩
  · rintro ⟨⟨⟨A, B⟩, hA, hB, hd⟩, hadj⟩
    exact ⟨A, B, hA, hB, hd, hadj⟩

private lemma sum_powerset_sdiff_eq (q : ℝ) (E₁ : Finset (Sym2 (Fin n))) :
    ∑ S ∈ E₁.powerset, (1 - q) ^ S.card * q ^ (E₁.card - S.card) = 1 := by
  have h := Finset.prod_add (fun _ : Sym2 (Fin n) => (1 - q)) (fun _ => q) E₁
  simp only [Finset.prod_const, show (1 - q) + q = 1 from by ring, one_pow] at h
  have hconv : ∀ S ∈ E₁.powerset,
      (1 - q) ^ S.card * q ^ (E₁ \ S).card =
      (1 - q) ^ S.card * q ^ (E₁.card - S.card) := by
    intro S hS
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  rw [Finset.sum_congr rfl hconv] at h; linarith

set_option maxHeartbeats 800000 in
private lemma gnpEventProb_edgeAbsent_le (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (E₀ : Finset (Sym2 (Fin n))) (hE₀ : E₀ ⊆ edgeFin n) :
    gnpEventProb n (1 - q) (fun G => Disjoint G.edgeFinset E₀) ≤ q ^ E₀.card := by
  let E := edgeFin n
  let E₁ := E \ E₀
  have hE₁_card : E₁.card + E₀.card = numEdges n := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hE₀]; rfl
  let g : Finset (Sym2 (Fin n)) → ℝ := fun S =>
    if Disjoint S E₀ then (1 - q) ^ S.card * q ^ (numEdges n - S.card) else 0
  let e := graphEdgeEquiv n
  have hri : ∀ G : SimpleGraph (Fin n),
      (if Disjoint G.edgeFinset E₀ then
        (1 - q) ^ G.edgeFinset.card * q ^ (numEdges n - G.edgeFinset.card) else 0) =
      g (e G).1 := by
    intro G; simp [e, graphEdgeEquiv, g]
  unfold gnpEventProb gnpProb
  simp only [show 1 - (1 - q) = q from by ring]
  simp_rw [hri]
  rw [Equiv.sum_comp e (fun y => g y.1), Finset.sum_coe_sort]
  have hstep : ∀ S ∈ E.powerset, g S =
      if S ⊆ E₁ then (1 - q) ^ S.card * q ^ (numEdges n - S.card) else 0 := by
    intro S hS; simp only [g]
    have hSE := Finset.mem_powerset.mp hS
    congr 1; exact propext ⟨fun h => Finset.subset_sdiff.mpr ⟨hSE, h⟩,
      fun h => Finset.disjoint_of_subset_left h Finset.sdiff_disjoint⟩
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.sum_filter]
  have hfilt : E.powerset.filter (· ⊆ E₁) = E₁.powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.trans Finset.sdiff_subset, h⟩⟩
  rw [hfilt]
  have hfactor : ∀ S ∈ E₁.powerset,
      (1 - q) ^ S.card * q ^ (numEdges n - S.card) =
      q ^ E₀.card * ((1 - q) ^ S.card * q ^ (E₁.card - S.card)) := by
    intro S hS
    rw [show numEdges n - S.card = E₀.card + (E₁.card - S.card) from by
      have := Finset.card_le_card (Finset.mem_powerset.mp hS); omega, pow_add]; ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, sum_powerset_sdiff_eq, mul_one]

private def crossEdges (p : ABPair n a b) : Finset (Sym2 (Fin n)) :=
  (p.1.1 ×ˢ p.1.2).image (fun xy => s(xy.1, xy.2))

private lemma crossEdges_sub_edgeFin (p : ABPair n a b) :
    crossEdges p ⊆ edgeFin n := by
  intro e he
  simp only [crossEdges, Finset.mem_image, Finset.mem_product] at he
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩ := he
  simp only [edgeFin, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← heq, Sym2.isDiag_iff_proj_eq]
  intro h
  have hxy : x = y := Sym2.mk_isDiag_iff.mp (by rwa [Sym2.isDiag_iff_proj_eq])
  exact absurd (hxy ▸ hy) (Finset.disjoint_left.mp p.2.2.2 hx)

private lemma mem_crossEdges_iff (p : ABPair n a b) (x y : Fin n) (hxy : x ≠ y) :
    s(x, y) ∈ crossEdges p ↔ (x ∈ p.1.1 ∧ y ∈ p.1.2) ∨ (y ∈ p.1.1 ∧ x ∈ p.1.2) := by
  simp only [crossEdges, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; subst h1; subst h2; exact ⟨ha, hb⟩
    · right; subst h1; subst h2; exact ⟨ha, hb⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · exact ⟨(y, x), ⟨hy, hx⟩, Sym2.eq_swap⟩

private lemma crossEdges_card (p : ABPair n a b) :
    (crossEdges p).card = a * b := by
  simp only [crossEdges]
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, p.2.1, p.2.2.1]
  · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 h
    simp only at h
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exfalso
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      exact Finset.disjoint_left.mp p.2.2.2 h1.1 (ha ▸ h2.2)

private lemma abPairPred_imp_disjoint (G : SimpleGraph (Fin n)) (p : ABPair n a b)
    (h : abPairPred n a b p G) : Disjoint G.edgeFinset (crossEdges p) := by
  rw [Finset.disjoint_left]
  intro e hG hC
  simp only [crossEdges, Finset.mem_image, Finset.mem_product] at hC
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩ := hC
  have hGe : G.Adj x y := by
    have hGe' := SimpleGraph.mem_edgeFinset.mp hG
    rw [← heq] at hGe'
    exact hGe'
  have hCe := h x hx y hy
  rw [SimpleGraph.compl_adj] at hCe
  exact hCe.2 hGe

private lemma gnpEventProb_abPair_le (n a b : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (p : ABPair n a b) :
    gnpEventProb n (1 - q) (abPairPred n a b p) ≤ q ^ (a * b) := by
  calc gnpEventProb n (1 - q) (abPairPred n a b p)
      ≤ gnpEventProb n (1 - q) (fun G => Disjoint G.edgeFinset (crossEdges p)) :=
        gnpEventProb_mono n (1 - q) (by linarith) (by linarith) _ _
          (fun G h => abPairPred_imp_disjoint G p h)
    _ ≤ q ^ (crossEdges p).card :=
        gnpEventProb_edgeAbsent_le n q hq hq1 (crossEdges p) (crossEdges_sub_edgeFin p)
    _ = q ^ (a * b) := by rw [crossEdges_card]

private lemma card_ABPair_le (n a b : ℕ) :
    Fintype.card (ABPair n a b) ≤ n.choose (a + b) * (a + b).choose a := by
  let U := (Finset.univ : Finset (Fin n))
  let T := U.powersetCard (a + b)
  let f : ABPair n a b → Finset (Fin n) × Finset (Fin n) :=
    fun ⟨⟨A, B⟩, _, _, _⟩ => (A ∪ B, A)
  have hf : Function.Injective f := by
    rintro ⟨⟨A1, B1⟩, hA1, hB1, hd1⟩ ⟨⟨A2, B2⟩, hA2, hB2, hd2⟩ heq
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨hunion, hA⟩ := heq; subst hA
    apply Subtype.ext; show (A1, B1) = (A1, B2); congr 1
    simp only [Prod.fst, Prod.snd] at hd1 hd2
    ext x; constructor
    · intro hx
      have hxu : x ∈ A1 ∪ B2 := hunion ▸ Finset.mem_union_right A1 hx
      exact (Finset.mem_union.mp hxu).elim
        (fun h => absurd h (Finset.disjoint_right.mp hd1 hx)) id
    · intro hx
      have hxu : x ∈ A1 ∪ B1 := hunion ▸ Finset.mem_union_right A1 hx
      exact (Finset.mem_union.mp hxu).elim
        (fun h => absurd h (Finset.disjoint_right.mp hd2 hx)) id
  let W : Finset (Finset (Fin n) × Finset (Fin n)) :=
    T.biUnion (fun S => {S} ×ˢ S.powersetCard a)
  have himg : ∀ p : ABPair n a b, f p ∈ W := by
    rintro ⟨⟨A, B⟩, hA, hB, hd⟩
    simp only [f, W, T, U, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨A ∪ B, by rw [Finset.card_union_of_disjoint hd]; omega,
      rfl, Finset.subset_union_left, hA⟩
  have hW : W.card ≤ T.card * (a + b).choose a := by
    calc W.card ≤ ∑ S ∈ T, ({S} ×ˢ S.powersetCard a).card :=
          Finset.card_biUnion_le
      _ = ∑ S ∈ T, (S.powersetCard a).card := by
          congr 1; ext S; simp [Finset.card_product, Finset.card_singleton]
      _ = ∑ S ∈ T, S.card.choose a := by
          congr 1; ext S; exact Finset.card_powersetCard a S
      _ ≤ ∑ _ ∈ T, (a + b).choose a := by
          apply Finset.sum_le_sum; intro S hS
          simp only [T, U, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
          rw [hS]
      _ = T.card * (a + b).choose a := by rw [Finset.sum_const, smul_eq_mul]
  calc Fintype.card (ABPair n a b)
      ≤ W.card :=
        Finset.card_le_card_of_injOn f (fun p _ => himg p) (fun _ _ _ _ h => hf h)
    _ ≤ T.card * (a + b).choose a := hW
    _ = n.choose (a + b) * (a + b).choose a := by
        congr 1
        simp only [T, U, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 400000 in
theorem gnpEventProb_hasKBip_le (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℕ) (ha : 1 ≤ a) (m : ℕ) (ham : a ≤ m - 1) :
    gnpEventProb n (1 - q) (fun G => HasKBip Gᶜ a (m - a)) ≤
    expKBipCount n q a m := by
  have hab : a + (m - a) = m := Nat.add_sub_cancel' (by omega)
  calc gnpEventProb n (1 - q) (fun G => HasKBip Gᶜ a (m - a))
      = gnpEventProb n (1 - q) (fun G => ∃ p : ABPair n a (m - a), abPairPred n a (m - a) p G) := by
        congr 1; ext G; exact hasKBip_iff_exists_abPair G a (m - a)
    _ ≤ ∑ p : ABPair n a (m - a), gnpEventProb n (1 - q) (abPairPred n a (m - a) p) :=
        gnpEventProb_union_bound n (1 - q) (by linarith) (by linarith) _
    _ ≤ ∑ _ : ABPair n a (m - a), q ^ (a * (m - a)) :=
        Finset.sum_le_sum (fun p _ => gnpEventProb_abPair_le n a (m - a) q hq hq1 p)
    _ = Fintype.card (ABPair n a (m - a)) * q ^ (a * (m - a)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.choose (a + (m - a)) * (a + (m - a)).choose a : ℕ) * q ^ (a * (m - a)) := by
        gcongr
        exact_mod_cast card_ABPair_le n a (m - a)
    _ = expKBipCount n q a m := by
        rw [hab]; unfold expKBipCount; push_cast; ring

end FirstMomentBound

section MainTheorems

set_option maxHeartbeats 400000 in
theorem expKBipCount_subcritical_star (m : ℕ) (hm : 3 ≤ m)
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hsmall : q =o[atTop] fun n => (n : ℝ) ^ (-(m : ℝ) / (m - 1))) :
    Tendsto (fun n => expKBipCount n (q n) 1 m) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := min 1 (ε / 2) with hc_def
  have hc : 0 < c := lt_min one_pos (by linarith)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcε2 : c ≤ ε / 2 := min_le_right _ _
  have hbound : c ^ (m - 1) / ((m - 1)! : ℝ) < ε := by
    calc c ^ (m - 1) / ((m - 1)! : ℝ)
        ≤ c / 1 := by
          gcongr
          · exact (pow_le_pow_of_le_one hc.le hc1 (by omega)).trans (pow_one c).le
          · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      _ = c := div_one c
      _ ≤ ε / 2 := hcε2
      _ < ε := by linarith
  have hstar := expKBipCount_star m hm c hc
  rw [Metric.tendsto_atTop] at hstar
  obtain ⟨N1, hN1⟩ := hstar (ε - c ^ (m - 1) / ((m - 1)! : ℝ)) (by linarith)
  have hbd := hsmall.bound hc
  obtain ⟨N2, hN2⟩ := hbd.exists_forall_of_atTop
  obtain ⟨N3, hN3⟩ := hq.exists_forall_of_atTop
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn2 : N2 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn3 : N3 ≤ n := le_of_max_le_right hn
  have hqn := hN3 n hn3
  have hqle : q n ≤ c * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1)) := by
    have h := hN2 n hn2
    rw [Real.norm_of_nonneg hqn.le,
        Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at h
    linarith
  have hnn : 0 ≤ expKBipCount n (q n) 1 m := by unfold expKBipCount; positivity
  have hle : expKBipCount n (q n) 1 m ≤
      expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1))) 1 m := by
    unfold expKBipCount; gcongr
  have hstar_n := hN1 n hn1
  rw [Real.dist_eq] at hstar_n
  have hnn2 : 0 ≤ expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1))) 1 m := by
    unfold expKBipCount; positivity
  have hup : expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1))) 1 m < ε := by
    linarith [abs_nonneg (expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1))) 1 m -
        c ^ (m - 1) / ↑(m - 1)!),
      le_abs_self (expKBipCount n (c * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1))) 1 m -
        c ^ (m - 1) / ↑(m - 1)!)]
  rw [Real.dist_eq, abs_of_nonneg (by linarith), sub_zero]
  linarith

theorem expKBipCount_subcritical_nonstar (m : ℕ) (hm : 3 ≤ m)
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hsmall : q =o[atTop] fun n => (n : ℝ) ^ (-(m : ℝ) / (m - 1)))
    (a : ℕ) (ha1 : 2 ≤ a) (ha2 : a ≤ m - 2) :
    Tendsto (fun n => expKBipCount n (q n) a m) atTop (nhds 0) := by
  have hbd := hsmall.bound one_pos
  have hvan := expKBipCount_nonstar_vanish m hm a ha1 ha2 1 one_pos
  apply squeeze_zero'
  · filter_upwards [hq] with n hn
    unfold expKBipCount; positivity
  · filter_upwards [hbd, hq] with n hn hqn
    show expKBipCount n (q n) a m ≤ expKBipCount n (1 * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1))) a m
    unfold expKBipCount
    have hqle : q n ≤ 1 * (n : ℝ) ^ (-(m : ℝ) / (↑m - 1)) := by
      rw [Real.norm_of_nonneg hqn.le, Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _), one_mul] at hn
      linarith
    gcongr
  · exact hvan

set_option maxHeartbeats 800000 in
theorem subcritical (m : ℕ) (hm : 3 ≤ m)
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hsmall : q =o[atTop] fun n => (n : ℝ) ^ (-(m : ℝ) / (m - 1))) :
    tendsToInProb (heredConnProp m) (fun n => 1 - q n) 1 := by
  apply tendsto_one_of_compl_tendsto_zero
  have hqbd : ∀ᶠ n in atTop, 0 < q n ∧ q n < 1 := by
    rw [Asymptotics.isLittleO_iff] at hsmall
    filter_upwards [hsmall one_pos, hq, eventually_gt_atTop 1] with n hn hqn hn1
    refine ⟨hqn, ?_⟩
    rw [Real.norm_of_nonneg hqn.le,
        Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hn
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hrp : (n : ℝ) ^ (-(m : ℝ) / (↑m - 1)) < 1 :=
      rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega))
        (div_neg_of_neg_of_pos (by simp; exact_mod_cast (show 0 < m by omega)) hm1pos)
    linarith
  have hstar := expKBipCount_subcritical_star m hm q hq hsmall
  have hnonstar : ∀ a, 2 ≤ a → a ≤ m - 2 →
      Tendsto (fun n => expKBipCount n (q n) a m) atTop (nhds 0) :=
    fun a ha1 ha2 => expKBipCount_subcritical_nonstar m hm q hq hsmall a ha1 ha2
  have hall_vanish : ∀ a, 1 ≤ a → a ≤ m - 1 →
      Tendsto (fun n => expKBipCount n (q n) a m) atTop (nhds 0) := by
    intro a ha1 ham
    by_cases ha : a = 1
    · subst ha; exact hstar
    · by_cases ham1 : a = m - 1
      · subst ham1
        have : (fun nn => expKBipCount nn (q nn) (m - 1) m) =
            (fun nn => expKBipCount nn (q nn) 1 m) := by
          ext nn; simp only [expKBipCount]
          have h1 : m.choose (m - 1) = m.choose 1 :=
            Nat.choose_symm_of_eq_add (show m = (m - 1) + 1 by omega)
          have h2 : (m - 1) * (m - (m - 1)) = 1 * (m - 1) := by
            have : m - (m - 1) = 1 := by omega
            rw [this, mul_one, one_mul]
          rw [h1, h2]
        rw [this]; exact hstar
      · exact hnonstar a (by omega) (by omega)
  have hcompl_bound : ∀ᶠ n in atTop,
      gnpEventProb n (1 - q n) (fun G => ¬heredConnProp m n G) ≤
      ∑ a ∈ Finset.Icc 1 (m - 1), expKBipCount n (q n) a m := by
    filter_upwards [hqbd] with n ⟨hqn, hq1⟩
    have h1 : gnpEventProb n (1 - q n) (fun G => ¬heredConnProp m n G) ≤
        gnpEventProb n (1 - q n) (fun G => HasSomeKBip Gᶜ m) :=
      gnpEventProb_mono n (1 - q n) (by linarith) (by linarith) _ _
        (fun G hG => kbip_of_not_heredConn (by omega) hG)
    have h2 : gnpEventProb n (1 - q n) (fun G => HasSomeKBip Gᶜ m) ≤
        ∑ a ∈ Finset.Icc 1 (m - 1), expKBipCount n (q n) a m := by
      apply le_trans
      · exact gnpEventProb_mono n (1 - q n) (by linarith) (by linarith) _ (fun G =>
          ∃ a : {x // x ∈ Finset.Icc 1 (m - 1)}, HasKBip Gᶜ ↑a (m - ↑a)) (fun G hG => by
          obtain ⟨a, ha1, ha2, hK⟩ := hG
          exact ⟨⟨a, Finset.mem_Icc.mpr ⟨ha1, ha2⟩⟩, hK⟩)
      apply le_trans
      · exact gnpEventProb_union_bound n (1 - q n) (by linarith) (by linarith)
          (fun (a : {x // x ∈ Finset.Icc 1 (m - 1)}) (G : SimpleGraph (Fin n)) => HasKBip Gᶜ ↑a (m - ↑a))
      have hrw : ∑ a ∈ Finset.Icc 1 (m - 1), expKBipCount n (q n) a m =
          ∑ a : {x // x ∈ Finset.Icc 1 (m - 1)}, expKBipCount n (q n) ↑a m :=
        Finset.sum_subtype (Finset.Icc 1 (m - 1)) (fun _ => Iff.rfl) _
      rw [hrw]
      exact Finset.sum_le_sum (fun a _ => by
        have hmem := a.2; rw [Finset.mem_Icc] at hmem
        exact gnpEventProb_hasKBip_le n (q n) hqn.le (by linarith) ↑a hmem.1 m hmem.2)
    linarith
  apply squeeze_zero_norm' (a := fun n => ∑ a ∈ Finset.Icc 1 (m - 1), expKBipCount n (q n) a m)
  · filter_upwards [hcompl_bound, hqbd] with n hbn ⟨hqn, hq1⟩
    rw [Real.norm_of_nonneg (gnpEventProb_nonneg n _ (by linarith) (by linarith) _)]
    exact hbn
  · rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 (m - 1), (0 : ℝ) from by simp]
    exact tendsto_finset_sum _ (fun a ha => by
      rw [Finset.mem_Icc] at ha; exact hall_vanish a ha.1 ha.2)

end MainTheorems

end HereditaryThreshold

end
