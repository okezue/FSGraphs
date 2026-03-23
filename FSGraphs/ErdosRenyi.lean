import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open SimpleGraph Finset BigOperators Filter Real

noncomputable section

namespace ErdosRenyi

def edgeFin (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬e.IsDiag)

def numEdges (n : ℕ) : ℕ := (edgeFin n).card

theorem numEdges_eq (n : ℕ) : numEdges n = n * (n - 1) / 2 := by
  simp only [numEdges, edgeFin]
  have h1 : (Finset.univ.filter (fun e : Sym2 (Fin n) => ¬e.IsDiag)).card =
      n.choose 2 := by
    have := @Sym2.card_subtype_not_diag (Fin n) _ _
    rw [Fintype.card_fin] at this
    rw [← this]
    simp [Fintype.card_subtype]
  rw [h1, Nat.choose_two_right]

noncomputable def gnpProb (n : ℕ) (p : ℝ) [DecidableEq (Fin n)]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card)

noncomputable def gnpEventProb (n : ℕ) (p : ℝ)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] : ℝ :=
  ∑ G : SimpleGraph (Fin n),
    if P G then @gnpProb n p (inferInstance) G (Classical.decRel _) else 0

structure Threshold where
  scale : ℕ → ℝ

def isSharpThreshold (P : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    [∀ n, DecidablePred (P n)] (t : Threshold) : Prop :=
  (∀ ε > 0, ∀ᶠ n in atTop,
    gnpEventProb n ((1 - ε) * t.scale n) (P n) > 1 - ε) ∧
  (∀ ε > 0, ∀ᶠ n in atTop,
    gnpEventProb n ((1 + ε) * t.scale n) (P n) < ε)

def tendsToInProb (P : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    [∀ n, DecidablePred (P n)]
    (pSeq : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun n => gnpEventProb n (pSeq n) (P n)) atTop (nhds L)

section ProbabilityInfra

open Classical

def fromEdgeSubset (n : ℕ) (S : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj v w := s(v, w) ∈ S ∧ v ≠ w
  symm v w h := by constructor; rw [Sym2.eq_swap]; exact h.1; exact h.2.symm
  loopless := ⟨fun {v} h => h.2 rfl⟩

def graphEdgeEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ {S : Finset (Sym2 (Fin n)) // S ∈ (edgeFin n).powerset} where
  toFun G := ⟨G.edgeFinset, by
    simp only [Finset.mem_powerset]; intro e he
    simp only [edgeFin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)⟩
  invFun := fun ⟨S, _⟩ => fromEdgeSubset n S
  left_inv G := by
    ext v w; simp only [fromEdgeSubset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, G.ne_of_adj h⟩⟩
  right_inv := by
    rintro ⟨S, hS⟩; simp only; congr 1; ext e; rw [SimpleGraph.mem_edgeFinset]
    refine Sym2.ind (fun a b => ?_) e
    simp only [SimpleGraph.mem_edgeSet, fromEdgeSubset]
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro he
      have hnd := (Finset.mem_filter.mp (Finset.mem_powerset.mp hS he)).2
      rw [Sym2.isDiag_iff_proj_eq] at hnd
      exact ⟨he, fun h => hnd (by simp [h])⟩

theorem gnp_total (n : ℕ) (p : ℝ) :
    ∑ G : SimpleGraph (Fin n),
      p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) = 1 := by
  let g : Finset (Sym2 (Fin n)) → ℝ :=
    fun S => p ^ S.card * (1 - p) ^ (numEdges n - S.card)
  let e := graphEdgeEquiv n
  have hri : ∀ G : SimpleGraph (Fin n),
      p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) = g (e G).val := by
    intro G; simp [e, graphEdgeEquiv, g]
  simp_rw [hri]
  have h1 : (∑ x : SimpleGraph (Fin n), g ↑(e x)) =
      ∑ y : {S : Finset (Sym2 (Fin n)) // S ∈ (edgeFin n).powerset}, g y.val :=
    Equiv.sum_comp e (fun y => g y.val)
  rw [h1, Finset.sum_coe_sort]
  have key : ∀ S ∈ (edgeFin n).powerset,
      g S = p ^ S.card * (1 - p) ^ ((edgeFin n) \ S).card := by
    intro S hS; simp only [g, numEdges]; congr 1
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  rw [Finset.sum_congr rfl key]
  have h := Finset.prod_add (fun _ : Sym2 (Fin n) => p) (fun _ => 1 - p) (edgeFin n)
  simp only [Finset.prod_const, add_sub_cancel, one_pow] at h; linarith

theorem gnpEventProb_add_compl (n : ℕ) (p : ℝ)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    gnpEventProb n p P + gnpEventProb n p (fun G => ¬P G) = 1 := by
  unfold gnpEventProb gnpProb
  simp only [← Finset.sum_add_distrib]
  have : ∀ G : SimpleGraph (Fin n),
      (if P G then p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) else 0) +
      (if ¬P G then p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) else 0) =
      p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) := by
    intro G; by_cases h : P G <;> simp [h]
  simp_rw [this]
  exact gnp_total n p

theorem gnpEventProb_compl (n : ℕ) (p : ℝ)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    gnpEventProb n p (fun G => ¬P G) = 1 - gnpEventProb n p P := by
  linarith [gnpEventProb_add_compl n p P]

theorem gnpEventProb_nonneg (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    0 ≤ gnpEventProb n p P := by
  apply Finset.sum_nonneg; intro G _
  split_ifs
  · exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  · exact le_refl 0

theorem gnpEventProb_le_one (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    gnpEventProb n p P ≤ 1 := by
  linarith [gnpEventProb_compl n p P,
    gnpEventProb_nonneg n p hp hp1 (fun G => ¬P G)]

theorem gnpEventProb_mono (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : SimpleGraph (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ G, P G → Q G) :
    gnpEventProb n p P ≤ gnpEventProb n p Q := by
  apply Finset.sum_le_sum; intro G _
  split_ifs with hP hQ hQ
  · exact le_refl _
  · exact absurd (hPQ G hP) hQ
  · exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  · exact le_refl _

theorem tendsto_one_of_compl_tendsto_zero
    (P : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    [∀ n, DecidablePred (P n)]
    (pSeq : ℕ → ℝ)
    (hc : Tendsto (fun n => gnpEventProb n (pSeq n) (fun G => ¬P n G)) atTop (nhds 0)) :
    tendsToInProb P pSeq 1 := by
  unfold tendsToInProb
  have heq : (fun n => gnpEventProb n (pSeq n) (P n)) =
      (fun n => 1 - gnpEventProb n (pSeq n) (fun G => ¬P n G)) := by
    ext n; linarith [gnpEventProb_compl n (pSeq n) (P n)]
  rw [heq]
  have h1 : Tendsto (fun n => 1 - gnpEventProb n (pSeq n) (fun G => ¬P n G))
      atTop (nhds (1 - 0)) := Tendsto.const_sub 1 hc
  simp only [sub_zero] at h1; exact h1

theorem gnpEventProb_union_bound {ι : Type*} [Fintype ι]
    (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ι → SimpleGraph (Fin n) → Prop) [∀ i, DecidablePred (Q i)] :
    gnpEventProb n p (fun G => ∃ i, Q i G) ≤ ∑ i, gnpEventProb n p (Q i) := by
  simp only [gnpEventProb, gnpProb]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro G _
  by_cases hex : ∃ i, Q i G
  · simp only [hex, ite_true]
    obtain ⟨i, hi⟩ := hex
    have hnn : 0 ≤ p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) :=
      mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    calc p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card)
        ≤ ∑ j : ι,
          if j = i then p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) else 0 := by
            simp
      _ ≤ ∑ j : ι,
          if Q j G then p ^ G.edgeFinset.card * (1 - p) ^ (numEdges n - G.edgeFinset.card) else 0 := by
            apply Finset.sum_le_sum; intro j _
            split_ifs with h1 h2 h2
            · exact le_refl _
            · subst h1; exact absurd hi h2
            · exact hnn
            · exact le_refl _
  · simp only [hex, ite_false]
    apply Finset.sum_nonneg; intro j _
    split_ifs
    · exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    · exact le_refl _

lemma edgeFinset_union_compl (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.edgeFinset ∪ Gᶜ.edgeFinset = edgeFin n := by
  ext e
  simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, edgeFin,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine Sym2.ind (fun a b => ?_) e
  simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, Sym2.mk_isDiag_iff]
  constructor
  · rintro (h | ⟨h1, _⟩) <;> [exact G.ne_of_adj h; exact h1]
  · intro hne
    by_cases h : G.Adj a b
    · exact Or.inl h
    · exact Or.inr ⟨hne, h⟩

lemma edgeFinset_disjoint_compl (n : ℕ) (G : SimpleGraph (Fin n)) :
    Disjoint G.edgeFinset Gᶜ.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e hG hGc
  rw [SimpleGraph.mem_edgeFinset] at hG hGc
  exact Sym2.ind (fun a b => by
    intro (hG : s(a,b) ∈ G.edgeSet) (hGc : s(a,b) ∈ Gᶜ.edgeSet)
    rw [SimpleGraph.mem_edgeSet] at hG; rw [SimpleGraph.mem_edgeSet] at hGc
    exact ((SimpleGraph.compl_adj G a b).mp hGc).2 hG) e hG hGc

theorem edgeFinset_compl_card (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = numEdges n := by
  have h := Finset.card_union_of_disjoint (edgeFinset_disjoint_compl n G)
  rw [edgeFinset_union_compl n G] at h
  unfold numEdges; omega

lemma edgeFinset_card_eq_instances (n : ℕ) (G : SimpleGraph (Fin n))
    (inst1 inst2 : Fintype ↥G.edgeSet) :
    @Finset.card _ (@Set.toFinset _ G.edgeSet inst1) =
    @Finset.card _ (@Set.toFinset _ G.edgeSet inst2) := by
  simp only [Set.toFinset_card]
  exact @Fintype.card_congr _ _ inst1 inst2 (Equiv.refl _)

theorem gnpProb_compl_eq (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    p ^ Gᶜ.edgeFinset.card * (1 - p) ^ (numEdges n - Gᶜ.edgeFinset.card)
    = (1 - p) ^ G.edgeFinset.card * (1 - (1 - p)) ^ (numEdges n - G.edgeFinset.card) := by
  have hcard := edgeFinset_compl_card n G
  set a := G.edgeFinset.card; set b := Gᶜ.edgeFinset.card
  rw [show b = numEdges n - a from by omega,
      show numEdges n - (numEdges n - a) = a from Nat.sub_sub_self (by omega),
      show 1 - (1 - p) = p from by ring]
  exact mul_comm _ _

def complEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) where
  toFun := fun G => Gᶜ
  invFun := fun G => Gᶜ
  left_inv := fun G => compl_compl G
  right_inv := fun G => compl_compl G

theorem gnpEventProb_compl_graph (n : ℕ) (p : ℝ)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    gnpEventProb n p (fun Y => P Yᶜ) = gnpEventProb n (1 - p) P := by
  simp only [gnpEventProb, gnpProb]
  apply Fintype.sum_equiv (complEquiv n)
  intro G
  simp only [complEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · have key := gnpProb_compl_eq n p Gᶜ
    convert key using 2 <;>
      simp only [SimpleGraph.edgeFinset, Set.toFinset_card, compl_compl] <;>
      (congr 1 <;> congr 1) <;>
      first
        | exact (Fintype.subsingleton _).elim _ _
        | (congr 1; exact (Fintype.subsingleton _).elim _ _)
  · rfl

end ProbabilityInfra

end ErdosRenyi

end
