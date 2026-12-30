module

public import Frankl.PairDualEquivalence

/-!
# Counting the rows meeting a specified block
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

def touch (V J : Finset α) : CubeFamily α := V.powerset \ (V \ J).powerset

lemma touch_iff : X ∈ touch V J ↔ X ⊆ V ∧ ∃ j ∈ J, j ∈ X := by
  rw [touch,mem_sdiff,mem_powerset,mem_powerset]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    by_contra! e
    exact h fun j hj => mem_sdiff.mpr ⟨v hj,fun y => e j y hj⟩
  rintro ⟨v,j,x,u⟩
  exact ⟨v,fun r => (mem_sdiff.mp (r u)).2 x⟩

lemma touch_cut (V J : Finset α) : Cut V (touch V J) := by
  refine ⟨sdiff_subset,?_⟩
  intro X x j hj
  obtain ⟨s,k,h,w⟩ := touch_iff.mp x
  exact touch_iff.mpr ⟨insert_subset hj s,k,h,mem_insert_of_mem w⟩

lemma touch_size (_h : J ⊆ V) :
    #(touch V J) + 2^#(V \ J) = 2^#V := by
  rw [touch,card_sdiff_of_subset (powerset_mono.mpr sdiff_subset),card_powerset,card_powerset]
  exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (card_le_card sdiff_subset))

lemma cube_off (o : i ∉ V) : mark i V.powerset = -(2:ℝ)^#V := by
  have a (X : Finset α) (h : X ∈ V.powerset) : i ∉ X :=
    fun x => o (mem_powerset.mp h x)
  rw [mark,sum_congr rfl (fun X h => ite_eq_right (a X h))]
  simp [card_powerset]

lemma touch_mark (hi : i ∈ V) :
    mark i (touch V J) = if i ∈ J then (2:ℝ)^#(V \ J) else 0 := by
  have e : mark i (touch V J) + mark i (V \ J).powerset = mark i V.powerset :=
    sum_sdiff (powerset_mono.mpr sdiff_subset)
  rw [cube_mark hi] at e
  split
  next h =>
    rw [cube_off (show i ∉ V \ J by simp [h])] at e
    linarith only [e]
  next h =>
    rw [cube_mark (mem_sdiff.mpr ⟨hi,h⟩)] at e
    linarith only [e]

lemma size_factor (h : J ⊆ V) :
    (2:ℝ)^#V = 2^#(V \ J)*2^#J := by
  rw [← pow_add,card_sdiff_of_subset h,Nat.sub_add_cancel (card_le_card h)]

lemma touch_level (h : J ⊆ V) :
    QuarterFC.level V (touch V J) = 1-1/2^#J := by
  have x : (#(touch V J):ℝ)+(2:ℝ)^#(V \ J) = 2^#V := by exact_mod_cast touch_size h
  rw [size_factor h] at x
  rw [QuarterFC.level,size_factor h,div_eq_iff (by positivity)]
  field_simp
  linarith only [x]

lemma touch_cash (h : J ⊆ V) (f : α → ℝ) :
    cash V (touch V J) f = (∑ i ∈ J, f i)/2^#J := by
  rw [cash_score,score,sum_congr (rfl : V = V) (fun i hi => congrArg (f i * ·) (touch_mark (J:=J) hi))]
  simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h,← sum_mul]
  rw [size_factor h]
  field_simp

end Frankl.PairCore
