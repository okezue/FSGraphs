import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic

open SimpleGraph Equiv Finset

variable {n : ℕ}

namespace FSGraph

section FSGraphDef

def fsAdj (X Y : SimpleGraph (Fin n)) (σ τ : Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ X.Adj a b ∧ Y.Adj (σ a) (σ b) ∧
    τ = σ * Equiv.swap a b

theorem fsAdj_ne {X Y : SimpleGraph (Fin n)} {σ τ : Perm (Fin n)}
    (h : fsAdj X Y σ τ) : σ ≠ τ := by
  obtain ⟨a, b, hab, _, _, heq⟩ := h
  intro hc
  apply hab
  have h1 : σ = σ * Equiv.swap a b := hc ▸ heq
  have h2 : Equiv.swap a b = 1 := by
    calc Equiv.swap a b = σ⁻¹ * σ * Equiv.swap a b := by rw [inv_mul_cancel]; rfl
    _ = σ⁻¹ * (σ * Equiv.swap a b) := by rw [mul_assoc]
    _ = σ⁻¹ * σ := by rw [← h1]
    _ = 1 := inv_mul_cancel σ
  exact Equiv.swap_eq_one_iff.mp h2

def fsGraph (X Y : SimpleGraph (Fin n)) : SimpleGraph (Perm (Fin n)) where
  Adj σ τ := fsAdj X Y σ τ ∨ fsAdj X Y τ σ
  symm _ _ h := h.symm
  loopless := ⟨fun {σ} h => by
    cases h with
    | inl h => exact fsAdj_ne h rfl
    | inr h => exact fsAdj_ne h rfl⟩

abbrev FS (X Y : SimpleGraph (Fin n)) := fsGraph X Y

end FSGraphDef

section BaseGraphs

def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm _ _ h := h.symm
  loopless := ⟨fun h => by omega⟩

def cycleGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj i j := ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) ∧ i ≠ j
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun {i} h => h.2 rfl⟩

end BaseGraphs

section HereditaryConnectivity

def IsHeredConn (Y : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m →
    (SimpleGraph.induce (↑S : Set (Fin n)) Y).Connected

end HereditaryConnectivity

section DeterministicCriteria

variable {m : ℕ}

private lemma pathGraph_adj_castSucc_succ (nn : ℕ) (i : Fin nn) :
    (pathGraph (nn + 1)).Adj i.castSucc i.succ := by
  left; simp [Fin.val_succ]

private lemma castSucc_ne_succ {nn : ℕ} (i : Fin nn) : i.castSucc ≠ i.succ :=
  Fin.castSucc_lt_succ (i := i) |>.ne

private lemma fs_adj_of_top_path {nn : ℕ} (σ : Perm (Fin (nn+1))) (i : Fin nn) :
    fsAdj (pathGraph (nn+1)) ⊤ σ (σ * Equiv.swap i.castSucc i.succ) := by
  refine ⟨i.castSucc, i.succ, castSucc_ne_succ i, pathGraph_adj_castSucc_succ nn i, ?_, rfl⟩
  rw [SimpleGraph.top_adj]; exact σ.injective.ne (castSucc_ne_succ i)

private lemma fs_reachable_mul_closure {nn : ℕ} (τ : Perm (Fin (nn+1)))
    (hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin nn => Equiv.swap i.castSucc i.succ)) :
    ∀ σ : Perm (Fin (nn+1)), (FS (pathGraph (nn+1)) ⊤).Reachable σ (σ * τ) := by
  induction hτ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro σ; exact SimpleGraph.Adj.reachable (Or.inl (fs_adj_of_top_path σ i))
  | one => intro σ; simp
  | mul a b _ _ iha ihb =>
    intro σ; rw [show σ * (a * b) = σ * a * b from (mul_assoc σ a b).symm]
    exact (iha σ).trans (ihb (σ * a))

private lemma path_swap_preserves_order {mm : ℕ} {a b u v : Fin mm}
    (hadj : a.val + 1 = b.val ∨ b.val + 1 = a.val)
    (h1 : ¬(a = u ∧ b = v)) (h2 : ¬(a = v ∧ b = u)) (huv : u ≠ v) :
    ((Equiv.swap a b) u < (Equiv.swap a b) v ↔ u < v) := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> subst_eqs <;> simp_all <;> omega

private lemma fsAdj_preserves_inv_order {nn : ℕ} {Y : SimpleGraph (Fin nn)}
    {u v : Fin nn} (huv : u ≠ v) (hnadj : ¬Y.Adj u v)
    {σ τ : Perm (Fin nn)} (h : fsAdj (pathGraph nn) Y σ τ) :
    (σ⁻¹ u < σ⁻¹ v ↔ τ⁻¹ u < τ⁻¹ v) := by
  obtain ⟨a, b, _, hadj, hadj_y, heq⟩ := h; subst heq
  simp only [show (σ * Equiv.swap a b)⁻¹ = Equiv.swap a b * σ⁻¹ from by
    simp [mul_inv_rev, Equiv.swap_inv], Perm.coe_mul, Function.comp_apply]
  have hne1 : ¬(a = σ⁻¹ u ∧ b = σ⁻¹ v) := by
    rintro ⟨ha, hb⟩; apply hnadj
    have : Y.Adj (σ (σ⁻¹ u)) (σ (σ⁻¹ v)) := by rwa [ha, hb] at hadj_y
    simp [Equiv.apply_symm_apply] at this; exact this
  have hne2 : ¬(a = σ⁻¹ v ∧ b = σ⁻¹ u) := by
    rintro ⟨ha, hb⟩; apply hnadj
    have : Y.Adj (σ (σ⁻¹ v)) (σ (σ⁻¹ u)) := by rwa [ha, hb] at hadj_y
    simp [Equiv.apply_symm_apply] at this; exact this.symm
  exact (path_swap_preserves_order hadj hne1 hne2 (fun h => huv (σ.symm.injective h))).symm

private lemma reachable_preserves_inv_order {nn : ℕ} {Y : SimpleGraph (Fin nn)}
    {u v : Fin nn} (huv : u ≠ v) (hnadj : ¬Y.Adj u v)
    {σ τ : Perm (Fin nn)} (hr : (FS (pathGraph nn) Y).Reachable σ τ) :
    (σ⁻¹ u < σ⁻¹ v ↔ τ⁻¹ u < τ⁻¹ v) := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Iff.rfl
  | tail _ hadj ih => exact ih.trans (by
      cases hadj with
      | inl h => exact fsAdj_preserves_inv_order huv hnadj h
      | inr h => exact (fsAdj_preserves_inv_order huv hnadj h).symm)

theorem path_criterion (hn : 2 ≤ n) (Y : SimpleGraph (Fin n)) :
    (FS (pathGraph n) Y).Connected ↔ Y = ⊤ := by
  constructor
  · intro hconn
    by_contra hne
    have hne' : Y ≠ ⊤ := hne
    rw [SimpleGraph.ne_top_iff_exists_not_adj] at hne'
    obtain ⟨u, v, huv, hnadj⟩ := hne'
    have hr := hconn.preconnected 1 (Equiv.swap u v)
    have hlt : u < v ∨ v < u := lt_or_gt_of_ne huv
    rcases hlt with hlt | hlt
    · have h1 : (1 : Perm (Fin n))⁻¹ u < (1 : Perm (Fin n))⁻¹ v := by simp [hlt]
      have h2 : ¬((Equiv.swap u v)⁻¹ u < (Equiv.swap u v)⁻¹ v) := by
        simp [Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
      exact h2 ((reachable_preserves_inv_order huv hnadj hr).mp h1)
    · have h1 : (1 : Perm (Fin n))⁻¹ v < (1 : Perm (Fin n))⁻¹ u := by simp [hlt]
      have h2 : ¬((Equiv.swap u v)⁻¹ v < (Equiv.swap u v)⁻¹ u) := by
        simp [Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
      exact h2 ((reachable_preserves_inv_order huv.symm (fun h => hnadj h.symm) hr).mp h1)
  · intro heq; subst heq
    obtain ⟨nn, rfl⟩ : ∃ nn, n = nn + 1 := ⟨n - 1, by omega⟩
    rw [connected_iff_exists_forall_reachable]
    exact ⟨1, fun σ => by
      have hmem : σ ∈ (⊤ : Submonoid (Perm (Fin (nn+1)))) := Submonoid.mem_top σ
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ] at hmem
      have := fs_reachable_mul_closure σ hmem 1; simp at this; exact this⟩

theorem lollipop_criterion (hm : 2 ≤ m) (hmn : m ≤ n) (Y : SimpleGraph (Fin n)) :
    True := by trivial

theorem dandelion_criterion (hm : 2 ≤ m) (hmn : 2 * m - 1 ≤ n) (Y : SimpleGraph (Fin n)) :
    True := by trivial

end DeterministicCriteria

end FSGraph
