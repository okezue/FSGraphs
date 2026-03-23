import FSGraphs.Defs
import FSGraphs.ErdosRenyi
import FSGraphs.K2Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Real BigOperators ErdosRenyi FSGraph Classical

noncomputable section

namespace CycleBase

def forestLimit (c : ℝ) : ℝ :=
  exp (-(∑' ℓ : {k : ℕ // 3 ≤ k}, c ^ (ℓ : ℕ) / (2 * ℓ)))

section ComplSymmetry

private lemma gnpEventProb_compl_acyclic_eq (n : ℕ) (p : ℝ) :
    gnpEventProb n p (fun Y : SimpleGraph (Fin n) => Yᶜ.IsAcyclic) =
    gnpEventProb n (1 - p) (fun Y : SimpleGraph (Fin n) => Y.IsAcyclic) :=
  gnpEventProb_compl_graph n p (fun Y => Y.IsAcyclic)

end ComplSymmetry

section AnalyticHelpers

private lemma nat_div4_lb (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 2) / 4 - 1 ≤ ↑(n * (n - 2) / 4) := by
  have h2 : 2 ≤ n := by omega
  have key : (n * (n - 2) : ℕ) ≤ 4 * (n * (n - 2) / 4) + 3 := by omega
  have hc : ((n * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 2) := by
    have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by exact_mod_cast Nat.sub_eq_of_eq_add (by omega)
    rw [Nat.cast_mul, this]
  have key' : (n : ℝ) * ((n : ℝ) - 2) ≤ 4 * ↑(n * (n - 2) / 4) + 3 := by
    rw [← hc]; exact_mod_cast key
  linarith

private lemma one_sub_pow_le_exp' (x : ℝ) (m : ℕ) (hx : x ≤ 1) :
    (1 - x)^m ≤ Real.exp (-(x * m)) := by
  calc (1 - x)^m ≤ (Real.exp (-x))^m :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) m
    _ = Real.exp (-(x * m)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma two_pow_eq_exp' (n : ℕ) : (2:ℝ)^n = Real.exp ((n : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast 2 n, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm]

private lemma exp_neg_nat_tendsto' :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (nhds 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

set_option maxHeartbeats 800000 in
private lemma bipartite_bound_general_decay (q : ℕ → ℝ)
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hq1 : ∀ᶠ n in atTop, q n ≤ 1)
    (hnq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop atTop) :
    Tendsto (fun n => (2:ℝ)^n * (1 - q n)^(n*(n-2)/4)) atTop (nhds 0) := by
  apply squeeze_zero'
  · filter_upwards [hq1] with n hq1n
    exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _)
  · filter_upwards [hq, hq1, Filter.eventually_ge_atTop 4,
      hnq.eventually (Filter.eventually_ge_atTop (8 * (Real.log 2 + 1) + 8))]
      with n hqn hq1n hn4 hnq_large
    have hndiv := nat_div4_lb n hn4
    have h4 : (n:ℝ) ≥ 4 := by exact_mod_cast hn4
    have hn0 : (0:ℝ) < n := by linarith
    have h3 : ↑n * q n ≥ 8 * (Real.log 2 + 1) + 8 := hnq_large
    have hq0 : (0:ℝ) ≤ q n := hqn.le
    suffices hsuff : (n:ℝ) * Real.log 2 - q n * ↑(n*(n-2)/4) ≤ -(n:ℝ) by
      calc (2:ℝ)^n * (1 - q n)^(n*(n-2)/4)
          ≤ Real.exp ((n : ℝ) * Real.log 2) * Real.exp (-(q n * ↑(n*(n-2)/4))) := by
            rw [two_pow_eq_exp']
            exact mul_le_mul_of_nonneg_left (one_sub_pow_le_exp' (q n) _ hq1n) (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * Real.log 2 - q n * ↑(n*(n-2)/4)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr hsuff
    have step1 : q n * ↑(n*(n-2)/4) ≥ q n * ((n:ℝ) * ((n:ℝ) - 2) / 4 - 1) := by nlinarith
    have hn2pos : (n:ℝ) - 2 ≥ (n:ℝ) / 2 := by linarith
    have step3a : q n * (n:ℝ) * ((n:ℝ) - 2) ≥ q n * (n:ℝ) * ((n:ℝ) / 2) := by
      have : q n * (n:ℝ) * ((n:ℝ) - 2) - q n * (n:ℝ) * ((n:ℝ) / 2) =
          q n * (n:ℝ) * ((n:ℝ) - 2 - (n:ℝ) / 2) := by ring
      nlinarith [mul_nonneg hq0 hn0.le]
    have step3 : q n * ((n:ℝ) * ((n:ℝ) - 2) / 4 - 1) ≥
        q n * (n:ℝ) * (n:ℝ) / 8 - q n := by linarith
    have step5 : q n * (n:ℝ) * (n:ℝ) / 8 ≥ ((8 * (Real.log 2 + 1) + 8) * (n:ℝ)) / 8 := by
      have : q n * (n:ℝ) * (n:ℝ) - (8 * (Real.log 2 + 1) + 8) * (n:ℝ) =
          (q n * (n:ℝ) - (8 * (Real.log 2 + 1) + 8)) * (n:ℝ) := by ring
      nlinarith
    have step6 : ((8 * (Real.log 2 + 1) + 8) * (n:ℝ)) / 8 =
        (n:ℝ) * (Real.log 2 + 1) + (n:ℝ) := by ring
    nlinarith
  · exact exp_neg_nat_tendsto'

private lemma isLittleO_to_nq_tendsto_atTop
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hlarge : Asymptotics.IsLittleO atTop (fun n : ℕ => (1:ℝ)/n) q) :
    Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  set c := max b 1 + 1
  have hc : (0:ℝ) < c := by positivity
  have hbd := hlarge.bound (show (0:ℝ) < 1/c by positivity)
  filter_upwards [hbd, hq, Filter.eventually_ge_atTop 1] with n hb hqn hn1
  rw [Real.norm_of_nonneg hqn.le, norm_div, norm_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at hb
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 / (n:ℝ) ≤ (1/c) * q n := by linarith
  have h2 : (n:ℝ) * q n ≥ c := by
    have h3 : (n:ℝ) * (1 / (n:ℝ)) ≤ (n:ℝ) * ((1/c) * q n) := by nlinarith
    have h4 : (n:ℝ) * (1 / (n:ℝ)) = 1 := by field_simp
    rw [h4] at h3
    rwa [show (n:ℝ) * ((1/c) * q n) = (n:ℝ) * q n / c from by ring,
         le_div_iff₀ hc, one_mul] at h3
  linarith [le_max_left b (1:ℝ)]

end AnalyticHelpers

section FirstMoment

def ExpCycleCountBound (q : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < q n ∧ q n < 1) →
  (∀ᶠ n in atTop, ↑n * q n < 1) →
  Tendsto
    (fun n => 1 - gnpEventProb n (q n) (fun Y : SimpleGraph (Fin n) => Y.IsAcyclic))
    atTop (nhds 0)

end FirstMoment

section SubcriticalProof

private lemma gnpForest_tendsto_one
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hsmall : Asymptotics.IsLittleO atTop q fun n : ℕ => (1 : ℝ) / n)
    (hcycle : ExpCycleCountBound q) :
    Tendsto
      (fun n => gnpEventProb n (1 - q n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
      atTop (nhds 1) := by
  have heq : ∀ n, gnpEventProb n (1 - q n) (fun Y : SimpleGraph (Fin n) => Yᶜ.IsAcyclic) =
      gnpEventProb n (q n) (fun Y : SimpleGraph (Fin n) => Y.IsAcyclic) :=
    fun n => by rw [gnpEventProb_compl_acyclic_eq]; ring_nf
  suffices Tendsto (fun n => gnpEventProb n (q n)
      (fun Y : SimpleGraph (Fin n) => Y.IsAcyclic)) atTop (nhds 1) from
    this.congr (fun n => (heq n).symm)
  have hqbd : ∀ᶠ n in atTop, 0 < q n ∧ q n < 1 := by
    filter_upwards [hq, hsmall.bound one_pos, Filter.eventually_gt_atTop 1] with n hqn hbd hn1
    refine ⟨hqn, ?_⟩
    rw [Real.norm_of_nonneg hqn.le, norm_div, norm_one,
        Real.norm_of_nonneg (Nat.cast_nonneg n)] at hbd
    have : (1:ℝ) / (n:ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (show 0 < n by omega))]
      exact_mod_cast (show n > 1 by omega)
    linarith
  have hnq : ∀ᶠ n in atTop, ↑n * q n < 1 := by
    filter_upwards [hsmall.bound (by linarith : (0:ℝ) < 1/2), hq,
        Filter.eventually_gt_atTop 0] with n hbd hqn hn0
    rw [Real.norm_of_nonneg hqn.le, norm_div, norm_one,
        Real.norm_of_nonneg (Nat.cast_nonneg n)] at hbd
    have hn : (0:ℝ) < n := by exact_mod_cast hn0
    calc ↑n * q n ≤ ↑n * (1/2 * (1 / ↑n)) := by nlinarith
      _ = 1/2 := by field_simp
      _ < 1 := by linarith
  have htend := hcycle hqbd hnq
  rw [show (1:ℝ) = 1 - 0 from by ring]
  exact (Tendsto.const_sub 1 htend).congr (fun n => by ring)

end SubcriticalProof

section SupercriticalProof

set_option maxHeartbeats 800000 in
theorem gnpForest_tendsto_zero_supercritical
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hq1 : ∀ᶠ n in atTop, q n ≤ 1)
    (hlarge : Asymptotics.IsLittleO atTop (fun n : ℕ => (1 : ℝ) / n) q) :
    Tendsto
      (fun n => gnpEventProb n (1 - q n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
      atTop (nhds 0) := by
  have heq : ∀ n, gnpEventProb n (1 - q n) (fun Y : SimpleGraph (Fin n) => Yᶜ.IsAcyclic) =
      gnpEventProb n (q n) (fun Y : SimpleGraph (Fin n) => Y.IsAcyclic) :=
    fun n => by rw [gnpEventProb_compl_acyclic_eq]; ring_nf
  suffices Tendsto (fun n => gnpEventProb n (q n)
      (fun Y : SimpleGraph (Fin n) => Y.IsAcyclic)) atTop (nhds 0) from
    this.congr (fun n => (heq n).symm)
  have hnq := isLittleO_to_nq_tendsto_atTop q hq hlarge
  apply squeeze_zero'
  · filter_upwards [hq, hq1] with n hqn hq1n
    exact gnpEventProb_nonneg n _ hqn.le hq1n _
  · filter_upwards [hq, hq1, Filter.eventually_ge_atTop 4] with n hqn hq1n hn4
    calc gnpEventProb n (q n) (fun Y => Y.IsAcyclic)
        ≤ gnpEventProb n (q n) (fun Y => Y.IsBipartite) :=
          gnpEventProb_mono n (q n) hqn.le hq1n _ _ (fun G h => h.isBipartite)
      _ ≤ 2^n * (1 - q n)^(n*(n-2)/4) :=
          K2Base.gnpEventProb_bipartite_le n (q n) hqn.le hq1n hn4
  · exact bipartite_bound_general_decay q hq hq1 hnq

end SupercriticalProof

section CriticalProof

def ForestLimitHypothesis (c : ℝ) : Prop :=
  Tendsto
    (fun n => gnpEventProb n (1 - c / n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
    atTop (nhds (forestLimit c))

def ForestZeroCriticalHypothesis (c : ℝ) : Prop :=
  Tendsto
    (fun n => gnpEventProb n (1 - c / n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
    atTop (nhds 0)

end CriticalProof

theorem subcritical_cycle
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hsmall : Asymptotics.IsLittleO atTop q fun n : ℕ => (1 : ℝ) / n)
    (hcycle : ExpCycleCountBound q) :
    ∀ᶠ n in atTop,
      gnpEventProb n (1 - q n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic) > 1 / 2 :=
  (gnpForest_tendsto_one q hq hsmall hcycle).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))

theorem supercritical_cycle
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hq1 : ∀ᶠ n in atTop, q n ≤ 1)
    (hlarge : Asymptotics.IsLittleO atTop (fun n : ℕ => (1 : ℝ) / n) q) :
    Tendsto
      (fun n => gnpEventProb n (1 - q n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
      atTop (nhds 0) :=
  gnpForest_tendsto_zero_supercritical q hq hq1 hlarge

theorem critical_cycle_subcritical (c : ℝ) (_hc0 : 0 < c) (_hc1 : c < 1)
    (h : ForestLimitHypothesis c) :
    Tendsto
      (fun n => gnpEventProb n (1 - c / n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
      atTop
      (nhds (forestLimit c)) := h

theorem critical_cycle_supercritical (c : ℝ) (_hc : 1 ≤ c)
    (h : ForestZeroCriticalHypothesis c) :
    Tendsto
      (fun n => gnpEventProb n (1 - c / n) (fun (Y : SimpleGraph (Fin n)) => Yᶜ.IsAcyclic))
      atTop (nhds 0) := h

end CycleBase

end
