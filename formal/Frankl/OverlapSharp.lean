module

public import Frankl.OverlapAssign

/-!
# Simultaneously minimizing the number of rows and fresh labels
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

theorem make_layout (n : fresh k ≤ #Z) : ∃ g, Layout Z g k := by
  let a := Nat.clog 2 (5*k+7)
  let b := Nat.clog 2 (k+2)
  have h : a + 2*b ≤ #Z := n
  have ap : 0 < a := positive_bits (by omega)
  have bp : 0 < b := positive_bits (by omega)
  have u : 5*k+7 ≤ 2^a := Nat.le_pow_clog (by decide) _
  have v : k+2 ≤ 2^b := Nat.le_pow_clog (by decide) _
  obtain ⟨U,i,ni⟩ := exists_subset_card_eq (show a ≤ #Z by omega)
  obtain ⟨V,j,nj⟩ := exists_subset_card_eq (show b ≤ #(Z \ U) by
    rw [card_sdiff_of_subset i];omega)
  have d : Disjoint U V := disjoint_sdiff.mono_right j
  have f : U ∪ V ⊆ Z := union_subset i (j.trans sdiff_subset)
  obtain ⟨W,l,nl⟩ := exists_subset_card_eq (show b ≤ #(Z \ (U ∪ V)) by
    rw [card_sdiff_of_subset f,card_union_of_disjoint d];omega)
  have m : Disjoint (U ∪ V) W := disjoint_sdiff.mono_right l
  obtain ⟨A,x,s⟩ := make_group (n:=5*k+6) i (by omega) (by rw [ni]; exact u)
  obtain ⟨P,y,t⟩ := make_group (n:=k+1) (j.trans (sdiff_subset (s:=Z))) (by omega)
    (by rw [nj]; exact v)
  obtain ⟨Q,z,r⟩ := make_group (n:=k+1) (l.trans (sdiff_subset (s:=Z))) (by omega)
    (by rw [nl]; exact v)
  exact ⟨_,assemble (card_pos.mp (by omega)).ne_empty x.toValid y.toValid z.toValid
    (x.meet y d) (x.meet z (disjoint_union_left.mp m).1)
    (y.meet z (disjoint_union_left.mp m).2) s t r⟩

theorem achieve (e : Fin 4 ↪ α) (s : Disjoint Z (points e)) (n : fresh k ≤ #Z) :
    ∃ H, Extremal e H k ∧ outside e H = Z := by
  obtain ⟨g,r⟩ := make_layout n
  have w := r.attains s
  exact ⟨_,w,w.actual (r.full s)⟩

theorem labels_iff (s : Disjoint Z (points e)) (k : ℕ) :
    (∃ H, Extremal e H k ∧ outside e H = Z) ↔ fresh k ≤ #Z := by
  refine ⟨?_,achieve e s⟩
  rintro ⟨H,w,rfl⟩
  exact w.labels

theorem sharp [Infinite α] (e : Fin 4 ↪ α) (k : ℕ) :
    ∃ H, Extremal e H k ∧ #(outside e H) = fresh k := by
  obtain ⟨V,v,u⟩ := Infinite.exists_superset_card_eq (points e) (#(points e)+fresh k) (by omega)
  have h : #(V \ points e) = fresh k := by rw [card_sdiff_of_subset v,u];omega
  obtain ⟨H,r,g⟩ := achieve e (Z:=V \ points e) sdiff_disjoint h.ge
  exact ⟨H,r,g ▸ h⟩


end Frankl.TwoTriples
