module

public import Frankl.PairEnergy

/-!
# Expansion bounds the total number of nonmaximal terms at a height
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r : ℕ} {c : Finset α → α} {q : α → ℝ}

/-- Every subsystem has union size at least (r-1/40) times its size. -/
def Expands (P : CubeFamily α) (r : ℕ) : Prop :=
  ∀ J ⊆ P, 40*r*#J ≤ 40*#(J.biUnion id)+#J

def Choice (P : CubeFamily α) (q : α → ℝ) (c : Finset α → α) : Prop :=
  ∀ X ∈ P, c X ∈ X ∧ ∀ j ∈ X, q j ^ 2 ≤ q (c X) ^ 2

lemma union_cost (J : CubeFamily α) (Y : Finset α) :
    #(J.biUnion id) ≤ #Y + ∑ X ∈ J, #(X \ Y) := by
  have a : J.biUnion id ⊆ Y ∪ J.biUnion (fun X => X \ Y) := by
    intro j x
    obtain ⟨Z,z,y⟩ := mem_biUnion.mp x
    by_cases h : j ∈ Y
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨Z,z,mem_sdiff.mpr ⟨y,h⟩⟩)
  exact (card_le_card a).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))

lemma height_term (u : Uniform P r) (v : Choice P q c) (h : X ∈ P) (t : ℝ)
    (y : Y = V.filter fun i => t ≤ q i ^ 2) (x : X ⊆ V)
    (z : 0 < #((X.erase (c X)) ∩ Y)) :
    #((X.erase (c X)) ∩ Y) + #(X \ Y) = r := by
  obtain ⟨j,g⟩ := card_pos.mp z
  obtain ⟨a,b⟩ := mem_inter.mp g
  have l := (v X h).1
  have m : c X ∈ Y := by
    rw [y] at b ⊢
    exact mem_filter.mpr ⟨x l,(mem_filter.mp b).2.trans ((v X h).2 _ (mem_of_mem_erase a))⟩
  have e : X.erase (c X) ∩ Y = (X ∩ Y).erase (c X) := by
    ext i
    simp
  have w := card_sdiff_add_card_inter X Y
  rw [u X h] at w
  rw [e,card_erase_of_mem (mem_inter.mpr ⟨l,m⟩)]
  have k := card_pos.mpr (show (X ∩ Y).Nonempty from ⟨_,mem_inter.mpr ⟨l,m⟩⟩)
  omega

theorem height_count (u : Uniform P r) (e : Expands P r) (v : Choice P q c)
    (p : P ⊆ V.powerset) (t : ℝ) :
    let Y := V.filter fun i => t ≤ q i ^ 2
    39*(∑ X ∈ P, #((X.erase (c X)) ∩ Y)) ≤ 40*#Y := by
  intro Y
  let f := fun X : Finset α => #(X.erase (c X) ∩ Y)
  let J := P.filter fun X => 0 < f X
  have j : J ⊆ P := filter_subset ..
  have a : #J ≤ ∑ X ∈ J, f X := by
    simpa using (sum_le_sum (s:=J) (f:=fun _ => 1) (g:=f)
      (fun X h => (mem_filter.mp h).2))
  have b : (∑ X ∈ J, f X) + (∑ X ∈ J, #(X \ Y)) = r*#J := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _X ∈ J, r := sum_congr rfl fun X h =>
        height_term u v (j h) t rfl (mem_powerset.mp (p (j h))) (mem_filter.mp h).2
      _ = _ := by simp [mul_comm]
  have g := e J j
  rw [mul_assoc] at g
  have l : ∑ X ∈ J, f X = ∑ X ∈ P, f X := sum_subset j fun X h z =>
    Nat.eq_zero_of_not_pos fun m => z (mem_filter.mpr ⟨h,m⟩)
  change 39 * (∑ X ∈ P, f X) ≤ 40 * #Y
  have m := union_cost J Y
  omega

end Frankl.FactorCosts
