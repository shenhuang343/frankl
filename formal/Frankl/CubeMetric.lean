module

public import Frankl.NearAverage

/-!
# Distance and ordered adjacencies on finite cubes
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def dist {β : Type*} [DecidableEq β] (A B : Finset β) := #(A \ B) + #(B \ A)

section
variable {β : Type*} [DecidableEq β]

theorem dist_balance (A B : Finset β) : dist A B + 2*#(A ∩ B) = #A + #B := by
  have a := card_sdiff_add_card_inter A B
  have b := card_sdiff_add_card_inter B A
  rw [inter_comm] at b
  unfold dist
  omega

lemma symm (A B : Finset β) : dist A B = dist B A := Nat.add_comm _ _

lemma through (A B C : Finset β) : dist A C ≤ dist A B + dist B C := by
  have split (D E F : Finset β) : #(D \ F) ≤ #(D \ E) + #(E \ F) := by
    apply le_trans (card_le_card ?_) (card_union_le _ _)
    intro i h
    obtain ⟨d,f⟩ := mem_sdiff.mp h
    by_cases e : i ∈ E
    · exact mem_union_right _ (mem_sdiff.mpr ⟨e,f⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨d,e⟩)
  unfold dist
  have := split A B C
  have := split C B A
  omega

lemma dist_zero (A B : Finset β) : dist A B = 0 ↔ A = B := by
  simp only [dist,Nat.add_eq_zero_iff,card_eq_zero,sdiff_eq_empty_iff_subset]
  exact ⟨fun ⟨a,b⟩ => Subset.antisymm a b,fun e => ⟨e.le,e.ge⟩⟩

lemma size_diff (A B : Finset β) : #A ≤ dist A B + #B := by
  have := dist_balance A B
  have := card_le_card (inter_subset_right (s₁:=A) (s₂:=B))
  omega

lemma fixed_bit (u : i ∉ X) (v : i ∉ Y) :
    dist (insert i X) (insert i Y) = dist X Y := by
  have e : insert i X ∩ insert i Y = insert i (X ∩ Y) := by
    ext j
    simp only [mem_inter,mem_insert]
    tauto
  have a := dist_balance (insert i X) (insert i Y)
  rw [e,card_insert_of_notMem (show i ∉ X ∩ Y by simp [u]),
    card_insert_of_notMem u,card_insert_of_notMem v] at a
  have := dist_balance X Y
  omega

lemma opposite (u : i ∉ X) (v : i ∉ Y) : dist X (insert i Y) = dist X Y + 1 := by
  have e : X ∩ insert i Y = X ∩ Y := by
    ext j
    rw [mem_inter,mem_insert,mem_inter]
    exact ⟨fun ⟨p,q⟩ => ⟨p,q.resolve_left (fun eq => u (eq ▸ p))⟩,fun ⟨p,q⟩ => ⟨p,.inr q⟩⟩
  have a := dist_balance X (insert i Y)
  rw [e,card_insert_of_notMem v] at a
  have := dist_balance X Y
  omega

lemma agree_else (t : dist X Y = 1) (a : i ∈ X) (b : i ∉ Y) (ne : j ≠ i) :
    j ∈ X ↔ j ∈ Y := by
  have u : i ∈ X \ Y := mem_sdiff.mpr ⟨a,b⟩
  have x := card_pos.mpr ⟨i,u⟩
  unfold dist at t
  constructor
  · intro h
    by_contra p
    exact ne (card_le_one.mp (by omega : #(X \ Y) ≤ 1) _ (mem_sdiff.mpr ⟨h,p⟩) _ u)
  intro h
  by_contra p
  have y : 0 < #(Y \ X) := card_pos.mpr ⟨j,mem_sdiff.mpr ⟨h,p⟩⟩
  omega

lemma agree (t : dist X Y = 1) (n : ¬ (i ∈ X ↔ i ∈ Y)) (ne : j ≠ i) :
    j ∈ X ↔ j ∈ Y := by
  by_cases a : i ∈ X
  · exact agree_else t a (fun b => n (iff_of_true a b)) ne
  have b : i ∈ Y := by by_contra v; exact n (iff_of_false a v)
  exact (agree_else ((symm _ _).trans t) b a ne).symm

end

def links (A B : CubeFamily α) :=
  ∑ X ∈ A, ∑ Y ∈ B, if dist X Y = 1 then 1 else 0

def arcs (A : CubeFamily α) := links A A

lemma links_symm (A B : CubeFamily α) : links A B = links B A := by
  unfold links
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [symm]

theorem arcs_union (d : Disjoint A B) :
    arcs (A ∪ B) = arcs A + arcs B + 2 * links A B := by
  unfold arcs links
  simp only [sum_union d,sum_add_distrib]
  have := links_symm A B
  unfold links at this
  omega

lemma once (h : ∀ X ∈ A, ∀ Y ∈ B, ∀ Z ∈ B,
    dist X Y = 1 → dist X Z = 1 → Y = Z) :
    links A B ≤ #A := by
  unfold links
  simp only [sum_boole]
  have b : ∀ X ∈ A, #{Y ∈ B | dist X Y = 1} ≤ 1 := by
    intro X x
    apply card_le_one.mpr
    intro Y y Z z
    obtain ⟨v,w⟩ := mem_filter.mp y
    obtain ⟨k,l⟩ := mem_filter.mp z
    exact h _ x _ v _ k w l
  simpa using sum_le_sum (s:=A) b


lemma across (d : ∀ X ∈ A, ∀ Y ∈ B, ¬ (i ∈ X ↔ i ∈ Y)) :
    links A B ≤ #A := by
  apply once
  intro X x Y y Z z p q
  ext j
  by_cases n : j = i
  · subst j
    have := d X x Y y
    have := d X x Z z
    tauto
  exact (agree p (d _ x _ y) n).symm.trans (agree q (d _ x _ z) n)

lemma trim (u : A ⊆ B) (C : CubeFamily α) : links A C ≤ links B C :=
  sum_le_sum_of_subset u

lemma links_union (A : CubeFamily α) (d : Disjoint B C) :
    links A (B ∪ C) = links A B + links A C := by
  simp [links,sum_union d,sum_add_distrib]

lemma arcs_zero : arcs (∅ : CubeFamily α) = 0 := by simp [arcs,links]
lemma arcs_one (X : Finset α) : arcs {X} = 0 := by simp [arcs,links,dist]


end Frankl.EdgeStability
