module

public import Frankl.BiasDirections

/-!
# Unit and double steps from cube deletions
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z y : α → ℤ}

lemma omit_row (p : P ⊆ V.powerset) (r : #X ≤ 1) (l : ∀ Y ∈ P, Y ⊆ X → Y = ∅) :
    Stable P (V.powerset.erase X) := by
  have f (A) (a : A ∈ V.powerset.erase X) (B) (b : B ∈ V.powerset)
      (w : B ⊆ X → B ≠ X ∨ B = ∅) : A ∪ B ∈ V.powerset.erase X := by
    obtain ⟨n,g⟩ := mem_erase.mp a
    refine mem_erase.mpr ⟨fun e => ?_,
      mem_powerset.mpr (union_subset (mem_powerset.mp g) (mem_powerset.mp b))⟩
    have m : B ⊆ X := e ▸ subset_union_right
    have k : B = ∅ := by
      rcases w m with h|h
      · by_contra s
        exact h (eq_of_subset_of_card_le m (by have := card_pos.mpr (ne_empty_iff_nonempty.mp s);omega))
      exact h
    rw [k,union_empty] at e
    exact n e
  exact ⟨fun _ a _ b => f _ a _ (mem_of_mem_erase b) (fun _ => Or.inl (mem_erase.mp b).1),
    fun _ a _ b => f _ a _ (p b) (fun m => Or.inr (l _ b m))⟩

lemma erase_bias (s : X ⊆ V) (hi : i ∈ V) :
    bias (V.powerset.erase X) i = if i ∈ X then -1 else 1 := by
  have q := add_sum_erase V.powerset (fun Y => if i ∈ Y then (1:ℝ) else -1) (mem_powerset.mpr s)
  change (if i ∈ X then (1:ℝ) else -1) + mark i (V.powerset.erase X) = mark i V.powerset at q
  rw [← to_mark,cube_mark hi] at q
  split <;> rename_i h
  · rw [ite_eq_left h] at q
    exact_mod_cast (show (bias (V.powerset.erase X) i:ℝ) = -1 from by linarith)
  rw [ite_eq_right h] at q
  exact_mod_cast (show (bias (V.powerset.erase X) i:ℝ) = 1 from by linarith)

lemma ones [Infinite α] (p : P ⊆ V.powerset) : Adds V P (fun _ => 1) := by
  refine (test (erase_subset ..) (omit_row (X:=∅) p (by simp)
    (fun _ _ h => subset_empty.mp h))).congr fun i hi => ?_
  simp [erase_bias (empty_subset _) hi]

lemma no_one (d : ¬ FC V P) (hi : i ∈ V) : {i} ∉ P :=
  fun b => d (DenseFC.subfamily (DenseFC.single_row (singleton_nonempty i) (by simp))
    (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr b))

theorem twos [Infinite α] (p : P ⊆ V.powerset) (d : ¬ FC V P) (hi : i ∈ V) :
    Adds V P (fun j => if j = i then 2 else 0) := by
  have l (Y) (y : Y ∈ P) (s : Y ⊆ {i}) : Y = ∅ := by
    by_contra n
    have t := card_pos.mpr (ne_empty_iff_nonempty.mp n)
    have e := eq_of_subset_of_card_le s (by rw [card_singleton];omega)
    exact no_one d hi (e ▸ y)
  have k := test (erase_subset ..) (omit_row (X:={i}) p (by simp) l)
  refine ((ones p).add (k.neg p d)).congr (fun j hj => ?_)
  simp only [erase_bias (singleton_subset_iff.mpr hi) hj,mem_singleton]
  split <;> norm_num

lemma Adds.signed [Infinite α] (a : Adds V P z) (p : P ⊆ V.powerset)
    (d : ¬ FC V P) (k : ℤ) : Adds V P (fun i => k * z i) := by
  refine ((a.mul k.toNat).add ((a.neg p d).mul (-k).toNat)).congr (fun _ _ => ?_)
  rw [mul_neg,← sub_eq_add_neg,← sub_mul,show (↑k.toNat:ℤ) - ↑(-k).toNat = k by omega]

def SameParity (V : Finset α) (z : α → ℤ) :=
  ∃ k : ℤ, ∃ a : α → ℤ, ∀ i ∈ V, z i = k + 2*a i

omit [DecidableEq α] in
lemma SameParity.sub (a : SameParity V z) (b : SameParity V y) :
    SameParity V (fun i => z i - y i) := by
  obtain ⟨k,u,g⟩ := a
  obtain ⟨l,v,h⟩ := b
  exact ⟨k-l,fun i => u i - v i,fun i hi => by dsimp only; rw [g i hi,h i hi];ring⟩

lemma parity (V : Finset α) (H : CubeFamily α) : SameParity V (bias H) :=
  ⟨-(#H:ℤ),fun i => (#(H.filter (i ∈ ·)):ℤ),fun i _ => by dsimp only [bias];omega⟩

theorem any_increment [Infinite α] (p : P ⊆ V.powerset) (d : ¬ FC V P) (t : SameParity V z) :
    Adds V P z := by
  obtain ⟨k,a,e⟩ := t
  have g (i) (hi : i ∈ V) := (twos p d hi).signed p d (a i)
  refine (((ones p).signed p d k).add (Adds.sum
    (w:=fun i j => a i * if j = i then 2 else 0) V g)).congr fun i hi => ?_
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl,e i hi]
  · ring
  intro j _ n
  rw [ite_eq_right (Ne.symm n),mul_zero]


end Frankl.SignedFC
