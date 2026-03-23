import FSGraphs.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Combinatorics.SimpleGraph.Subgraph

open SimpleGraph Finset Classical

namespace FSGraph

variable {n m : ℕ}

def HasKBip (H : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  ∃ (A B : Finset (Fin n)),
    A.card = a ∧ B.card = b ∧ Disjoint A B ∧
    ∀ x ∈ A, ∀ y ∈ B, H.Adj x y

def HasSomeKBip (H : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ m - 1 ∧ HasKBip H a (m - a)

private lemma walk_in_A {Y : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬Y.Adj a b)
    {x v : ↥(↑(A ∪ B) : Set (Fin n))}
    (hx : (x : Fin n) ∈ A)
    (w : (SimpleGraph.induce (↑(A ∪ B) : Set (Fin n)) Y).Walk x v) :
    (v : Fin n) ∈ A := by
  induction w with
  | nil => exact hx
  | @cons u w' _ hadj _ ih =>
    apply ih
    have hadj_Y : Y.Adj (↑u) (↑w') := hadj
    have hw'_mem : (↑w' : Fin n) ∈ A ∪ B :=
      Finset.mem_coe.mp w'.prop
    rcases Finset.mem_union.mp hw'_mem with h | h
    · exact h
    · exact absurd hadj_Y (hnoedge _ hx _ h)

private theorem induce_not_connected_of_partition
    (Y : SimpleGraph (Fin n))
    (A B : Finset (Fin n))
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisj : Disjoint A B)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬Y.Adj a b) :
    ¬(SimpleGraph.induce (↑(A ∪ B) : Set (Fin n)) Y).Connected := by
  intro hc
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hy⟩ := hBne
  have hxS : x ∈ (↑(A ∪ B) : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_union_left B hx)
  have hyS : y ∈ (↑(A ∪ B) : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_union_right A hy)
  obtain ⟨w⟩ := hc ⟨x, hxS⟩ ⟨y, hyS⟩
  exact absurd (walk_in_A hnoedge hx w) (Finset.disjoint_right.mp hdisj hy)

theorem not_heredConn_of_kbip {Y : SimpleGraph (Fin n)}
    (hm : 2 ≤ m) (hK : HasSomeKBip Yᶜ m) :
    ¬IsHeredConn Y m := by
  obtain ⟨a, ha1, ha2, A, B, hAc, hBc, hdisj, hadj⟩ := hK
  intro hY
  have hABc : (A ∪ B).card = m := by
    rw [Finset.card_union_of_disjoint hdisj]; omega
  have hconn := hY (A ∪ B) hABc
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hnoedge : ∀ x ∈ A, ∀ y ∈ B, ¬Y.Adj x y := by
    intro x hx y hy hYadj
    exact ((SimpleGraph.compl_adj Y x y).mp (hadj x hx y hy)).2 hYadj
  exact induce_not_connected_of_partition Y A B hAne hBne hdisj hnoedge hconn

theorem kbip_of_not_heredConn {Y : SimpleGraph (Fin n)}
    (hm : 2 ≤ m) (hnotH : ¬IsHeredConn Y m) :
    HasSomeKBip Yᶜ m := by
  simp only [IsHeredConn, not_forall, exists_prop] at hnotH
  obtain ⟨S, hSc, hdisc⟩ := hnotH
  rw [SimpleGraph.connected_iff] at hdisc
  push_neg at hdisc
  have hne : Nonempty ↑(↑S : Set (Fin n)) := by
    rw [Set.nonempty_coe_sort, Finset.coe_nonempty]
    exact Finset.card_pos.mp (by omega)
  have hnotPre : ¬(SimpleGraph.induce (↑S : Set (Fin n)) Y).Preconnected :=
    fun h => absurd hne (not_nonempty_iff.mpr (hdisc h))
  simp only [SimpleGraph.Preconnected] at hnotPre
  push_neg at hnotPre
  obtain ⟨u, v, hnr⟩ := hnotPre
  set G := SimpleGraph.induce (↑S : Set (Fin n)) Y
  let Cu := G.connectedComponentMk u
  let A := S.filter (fun x =>
    ∃ (h : x ∈ (↑S : Set (Fin n))),
      G.connectedComponentMk ⟨x, h⟩ = Cu)
  let B := S \ A
  have hAsubS : A ⊆ S := Finset.filter_subset _ _
  have hBsubS : B ⊆ S := Finset.sdiff_subset
  have hABunion : A ∪ B = S := Finset.union_sdiff_of_subset hAsubS
  have hABdisj : Disjoint A B := disjoint_sdiff_self_right
  have hu_in_A : (u : Fin n) ∈ A := by
    simp only [A, Finset.mem_filter]
    exact ⟨u.prop, u.prop, rfl⟩
  have hv_not_A : (v : Fin n) ∉ A := by
    simp only [A, Finset.mem_filter, not_and]
    intro _
    push_neg
    intro hv heq
    apply hnr
    rw [show v = ⟨↑v, hv⟩ from Subtype.ext rfl]
    exact (ConnectedComponent.exact heq).symm
  have hv_in_B : (v : Fin n) ∈ B :=
    Finset.mem_sdiff.mpr ⟨v.prop, hv_not_A⟩
  have hAne : A.Nonempty := ⟨u, hu_in_A⟩
  have hBne : B.Nonempty := ⟨v, hv_in_B⟩
  have hnoYedge : ∀ a ∈ A, ∀ b ∈ B, ¬Y.Adj a b := by
    intro a ha b hb hYab
    have ha_mem : a ∈ (↑S : Set (Fin n)) := hAsubS ha
    have hb_mem : b ∈ (↑S : Set (Fin n)) := hBsubS hb
    have hGab : G.Adj ⟨a, ha_mem⟩ ⟨b, hb_mem⟩ := hYab
    have ha_Cu : G.connectedComponentMk ⟨a, ha_mem⟩ = Cu := by
      simp only [A, Finset.mem_filter] at ha; exact ha.2.choose_spec
    have hb_Cu : G.connectedComponentMk ⟨b, hb_mem⟩ = Cu := by
      rw [← ConnectedComponent.sound hGab.reachable]; exact ha_Cu
    exact absurd
      (show b ∈ A from Finset.mem_filter.mpr ⟨hBsubS hb, hb_mem, hb_Cu⟩)
      ((Finset.mem_sdiff.mp hb).2)
  have hcompl_edge : ∀ a ∈ A, ∀ b ∈ B, Yᶜ.Adj a b := by
    intro a ha b hb
    rw [SimpleGraph.compl_adj]
    exact ⟨fun heq => absurd (heq ▸ ha) ((Finset.mem_sdiff.mp hb).2),
           hnoYedge a ha b hb⟩
  have hBcard_pos : 0 < B.card := Finset.card_pos.mpr hBne
  refine ⟨A.card, Finset.card_pos.mpr hAne, ?_, A, B, rfl, ?_, hABdisj, hcompl_edge⟩
  · have : A.card + B.card = m := by
      rw [← Finset.card_union_of_disjoint hABdisj, hABunion, hSc]
    omega
  · have : A.card + B.card = m := by
      rw [← Finset.card_union_of_disjoint hABdisj, hABunion, hSc]
    omega

theorem heredConn_iff_no_kbip (Y : SimpleGraph (Fin n)) (hm : 2 ≤ m) :
    IsHeredConn Y m ↔ ¬HasSomeKBip Yᶜ m := by
  constructor
  · intro h hK; exact not_heredConn_of_kbip hm hK h
  · intro h; by_contra hnotH; exact h (kbip_of_not_heredConn hm hnotH)

end FSGraph
