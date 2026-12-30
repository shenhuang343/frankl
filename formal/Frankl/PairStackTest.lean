module

public import Frankl.PairFixedRows

/-!
# A necessary inequality from a full lower layer and a selected upper layer
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

lemma cut_joined (d : Cut V D) : Joined D :=
  fun _ x _ y => SingleFace.upward d.rises x subset_union_left
    (union_subset (mem_powerset.mp (d.fit x)) (mem_powerset.mp (d.fit y)))

lemma joined_stack (i : α) (a : A ⊆ V.powerset) (g : Joined A) (d : Cut V D) :
    Joined (stack i A D) := by
  have b (X Y : Finset α) (x : X ∈ A) (y : Y ∈ D) : X ∪ insert i Y ∈ stack i A D := by
    have c := SingleFace.upward d.rises y subset_union_right
      (union_subset (mem_powerset.mp (a x)) (mem_powerset.mp (d.fit y)))
    exact mem_union_right _ (mem_image.mpr ⟨_,c,by rw [union_insert]⟩)
  intro X x Y y
  rcases mem_union.mp x with h|h <;> rcases mem_union.mp y with l|l
  · exact mem_union_left _ (g _ h _ l)
  · obtain ⟨Y,u,rfl⟩ := mem_image.mp l
    exact b _ _ h u
  · obtain ⟨X,u,rfl⟩ := mem_image.mp h
    rw [union_comm]
    exact b _ _ l u
  exact mem_union_right _ (fixed_closed i (cut_joined d) _ h _ l)

lemma cash_score (V : Finset α) (P : CubeFamily α) (f : α → ℝ) :
    cash V P f = score V f P / 2^#V := by
  rw [cash,dot,score,sum_div]
  exact sum_congr rfl fun i _ => by unfold QuarterFC.direction;ring

lemma cash_cube (V : Finset α) (f : α → ℝ) : cash V V.powerset f = 0 := by
  rw [cash_score,Restricted.cube_score,zero_div]

omit [DecidableEq α] in
lemma level_cube (V : Finset α) : QuarterFC.level V V.powerset = 1 := by
  simp [QuarterFC.level,card_powerset]

lemma cut_cube (V : Finset α) : Cut V V.powerset := by
  exact ⟨Subset.rfl,fun _ x _ h => mem_powerset.mpr (insert_subset h (mem_powerset.mp x))⟩

theorem upper_test (o : i ∉ V) (d : Cut V D)
    (u : Extensions (insert i V) P f) (l : P ⊆ stack i V.powerset D) :
    f i*(1-QuarterFC.level V D) ≤ cash V D f := by
  have a := u _ (joined_stack i Subset.rfl (Restricted.cube_joined V) d) l
  have b : 0 ≤ cash (insert i V) (stack i V.powerset D) f := by
    rw [cash_score]
    exact div_nonneg a (by positivity)
  rw [cash_split o Subset.rfl d.fit,cash_cube,level_cube] at b
  linarith only [b]

end Frankl.PairCore
