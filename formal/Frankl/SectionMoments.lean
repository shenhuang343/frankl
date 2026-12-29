module

public import Frankl.MomentCost

/-!
# Moment estimates from two sections of an increasing set
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def total (V : Finset α) (P : CubeFamily α) := ∑ j ∈ V, mark j P

noncomputable def second (V : Finset α) (P : CubeFamily α) := ∑ j ∈ V, (mark j P)^2

lemma low_rises (i : α) (r : Rising (insert i V) P) :
    Rising V (face₀ V P) := by
  intro X x j hj
  obtain ⟨u,b⟩ := mem_face₀.mp x
  exact mem_face₀.mpr ⟨insert_subset_iff.mpr ⟨hj,u⟩,r _ b _ (mem_insert_of_mem hj)⟩

lemma high_rises (r : Rising (insert i V) P) : Rising V (face₁ i V P) := by
  intro X x j hj
  obtain ⟨u,b⟩ := mem_face₁.mp x
  rw [mem_face₁,insert_comm i]
  exact ⟨insert_subset_iff.mpr ⟨hj,u⟩,r _ b _ (mem_insert_of_mem hj)⟩

lemma mark_stack (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    mark i (stack i A B) = (#B:ℝ) - #A := by
  rw [mark,stack,sum_union (independent o a B),sum_image (lift_inj o b)]
  have u : (∑ X ∈ A, if i ∈ X then (1:ℝ) else -1) = -#A := by
    rw [sum_congr rfl (fun _ x => ite_eq_right (off o a x))]
    simp
  rw [u]
  simp
  ring

lemma other_mark (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (j : α) (hj : j ∈ V) :
    mark j (stack i A B) = mark j A + mark j B := by
  have u : j ≠ i := fun e => o (e ▸ hj)
  simp [mark,stack,sum_union (independent o a B),sum_image (lift_inj o b),u]

lemma stack_total (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    total (insert i V) (stack i A B) = mark i (stack i A B) + total V A + total V B := by
  rw [total,sum_insert o,sum_congr rfl (other_mark o a b),sum_add_distrib,total,total,add_assoc]

lemma stack_second (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (r : Rising V A) (t : Rising V B) :
    (mark i (stack i A B))^2 + second V A + second V B ≤ second (insert i V) (stack i A B) := by
  rw [second,second,second,sum_insert o,add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  rw [other_mark o a b j hj]
  linarith only [mul_nonneg (mark_nonneg a r hj) (mark_nonneg b t hj)]


/-- All counts use the size of the full cube as denominator. -/
structure Sections (M n s t d : ℝ) : Prop where
  bound : d ≤ M-n
  sides : ∃ x y, Admissible ((M-n)/M-d/M) x ∧ Admissible ((M-n)/M+d/M) y ∧
    s/M = d/M + (x+y)/2
  gain : 4*(M-n)*n+M*d ≤ M*s+4*t

lemma section_data (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (r : Rising V A) (t : Rising V B) :
    Sections ((2:ℝ)^#(insert i V)) #(stack i A B) (total (insert i V) (stack i A B))
      (second (insert i V) (stack i A B)) (mark i (stack i A B)) := by
  have z := stack_second o a b r t
  rw [mark_stack o a b] at z
  rw [card_insert_of_notMem o,pow_succ,stack_total o a b,stack_size o a b,mark_stack o a b,
    Nat.cast_add]
  have M : (0:ℝ) < 2^#V := by positivity
  constructor
  · have w : (#B:ℝ) ≤ 2^#V := by
      exact_mod_cast (card_le_card b).trans_eq (card_powerset V)
    linarith only [w]
  · refine ⟨total V B / 2^#V,total V A / 2^#V,?_,?_,?_⟩
    · refine from_mark b t ?_ (div_mul_cancel₀ _ M.ne')
      field_simp
      ring
    · refine from_mark a r ?_ (div_mul_cancel₀ _ M.ne')
      field_simp
      ring
    field_simp
    ring
  have f : 4*((2:ℝ)^#V-#A)*#A ≤ 2^#V * total V A + 2*second V A := second_moment a r
  have g : 4*((2:ℝ)^#V-#B)*#B ≤ 2^#V * total V B + 2*second V B := second_moment b t
  linarith only [z,f,g]

theorem sections (p : P ⊆ V.powerset) (r : Rising V P) (hi : i ∈ V) :
    Sections ((2:ℝ)^#V) #P (total V P) (second V P) (mark i P) := by
  have o := notMem_erase i V
  have q : P ⊆ (insert i (V.erase i)).powerset := by rwa [insert_erase hi]
  have t : Rising (insert i (V.erase i)) P := by rwa [insert_erase hi]
  have z := section_data (A:=face₀ (V.erase i) P) (B:=face₁ i (V.erase i) P)
    o (filter_subset ..) (filter_subset ..) (low_rises i t) (high_rises t)
  rw [insert_erase hi,← EdgeStability.split o q] at z
  exact z


lemma Sections.normalize {M n s t d : ℝ} (v : Sections M n s t d)
    (m : 0 < M) (e : Admissible ((M-n)/M) (s/M)) (x : 0 ≤ d)
    (w : t ≤ d*s) (u : 4*(M-n)*n ≤ M*s+2*t) :
    Shape ((M-n)/M) (s/M) (t/M^2) (d/M) := by
  refine ⟨e,v.sides,div_nonneg x m.le,div_le_div_of_nonneg_right v.bound m.le,?_,?_,?_⟩
  · field_simp
    linarith only [w]
  · field_simp
    linarith only [u]
  field_simp
  linarith only [v.gain]

theorem cube_shape (p : P ⊆ V.powerset) (r : Rising V P) (v : V.Nonempty) :
    ∃ d, Shape (((2:ℝ)^#V - #P) / 2^#V) (total V P / 2^#V)
      (second V P / (2^#V)^2) d := by
  obtain ⟨i,hi,h⟩ := exists_max_image V (fun j => mark j P) v
  have m : (0:ℝ) < 2^#V := by positivity
  have f := from_mark p r (h:=((2:ℝ)^#V-#P)/2^#V) (s:=total V P/2^#V)
    (div_mul_cancel₀ _ m.ne') (div_mul_cancel₀ _ m.ne')
  refine ⟨_,(sections p r hi).normalize m f (mark_nonneg p r hi) ?_ (second_moment p r)⟩
  rw [total,second,mul_sum]
  refine sum_le_sum (fun j hj => ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h j hj) (mark_nonneg p r hj)

end Frankl.FinerFC
