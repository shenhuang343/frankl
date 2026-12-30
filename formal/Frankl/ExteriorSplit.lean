module

public import Frankl.ExteriorCount

/-!
# The three contributions to an exterior frequency
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma contribution (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (B : Cells) (i : α) :
    (∑ X ∈ others e H Z, if part e H X = B then
      (if i ∉ X then (#B:ℤ) else 0) else 0) = (holes (group e H Z B) i:ℤ)*#B := by
  rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma ordinary_sum (r : Pattern e H Z) (i : α) :
    (∑ X ∈ others e H Z, if i ∉ X then (#(part e H X):ℤ) else 0) =
      (holes (group e H Z middle) i:ℤ)*#middle + (holes (group e H Z wingL) i:ℤ)*#wingL +
      (holes (group e H Z wingR) i:ℤ)*#wingR := by
  rw [← contribution,← contribution,← contribution,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun X x => ?_
  have a : middle ≠ wingL := by decide
  have b : middle ≠ wingR := by decide
  have c : wingL ≠ wingR := by decide
  rcases r.shape X x with w|w|w <;> simp only [w,ite_true,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right a.symm,ite_eq_right b.symm,ite_eq_right c.symm,add_zero,zero_add]

theorem by_group (r : Pattern e H Z) (v : i ∈ Z) :
    holes H i = 4 + 7*holes (group e H Z middle) i +
      10*holes (group e H Z wingL) i + 10*holes (group e H Z wingR) i := by
  have w : i ∉ points e := disjoint_left.mp (tag_disjoint (cube_active r.full)) v
  have y := mem_erase.mpr ⟨cube_nonempty r.base r.full,cube_active r.full⟩
  have h := outside_count w H
  rw [← sum_erase_add _ _ (active_base (exact_in r.base)),← sum_erase_add _ _ y,
      ← show others e H Z = ((tags e H).erase ∅).erase Z from rfl,ordinary_sum r] at h
  simp [v,r.base,core_rows.1,
    centre_rows.1,wing_rows.1,wing_rows.2.1] at h
  omega

lemma group_zero (v : i ∈ Z) (h : i ∉ absent e H Z B) : holes (group e H Z B) i = 0 := by
  apply no_holes
  intro X x
  by_contra y
  exact h (absent_of_group x (mem_sdiff.mpr ⟨v,y⟩))

lemma only_left (r : Extremal e H k) (p : part e H Z = cube)
    (h : i ∈ absent e H Z wingL) : holes H i = 4 + 10*holes (group e H Z wingL) i := by
  have w := r.pattern p
  have v := absent_sub _ _ _ _ h
  have a := disjoint_left.mp (w.disjoint r.closed (B:=wingL) (L:=middle) (by decide)) h
  have b := disjoint_left.mp (w.disjoint r.closed (B:=wingL) (L:=wingR) (by decide)) h
  rw [by_group w v,group_zero v a,group_zero v b]
  omega


end Frankl.Exterior
