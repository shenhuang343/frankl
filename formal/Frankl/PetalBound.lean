module

public import Frankl.BiasStep

/-!
# A local necessary inequality without the linearity assumption
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ}

noncomputable def price (q : α → ℝ) (W : Finset α) :=
  (∑ j ∈ W, q j) / ((2:ℝ)^#W-1)

lemma toll_sum (s : W ⊆ V) (q : α → ℝ) :
    ∑ j ∈ V, q j * toll W j = price q W := by
  simp only [toll,mul_ite,mul_zero,mul_one_div,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr s,← sum_div]
  rfl

theorem cost_bound (a : P ⊆ V.powerset) (e : ∅ ∉ P) (w : ∀ j ∈ V, 0 ≤ q j) :
    score V q (hit V P) / #(hit V P) ≤ ∑ W ∈ P, price q W := by
  calc
    _ = ∑ j ∈ V, q j * rate V P j := by simp only [score,rate,sum_div,mul_div_assoc]
    _ ≤ ∑ j ∈ V, q j * (∑ W ∈ P, toll W j) := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (rate_bound a e hj) (w j hj)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun W h => toll_sum (mem_powerset.mp (a h)) q

theorem local_bound (a : P ⊆ V.powerset) (e : ∅ ∉ P) (w : ∀ j ∈ V, 0 ≤ q j)
    {t : ℝ} (s : t * #(hit V P) ≤ score V q (hit V P)) :
    t ≤ ∑ W ∈ P, price q W :=
  ((le_div_iff₀ (by exact_mod_cast card_pos.mpr (hit_nonempty a e) :
    (0:ℝ) < #(hit V P))).mpr s).trans (cost_bound a e w)

lemma link_fit (p : P ⊆ V.powerset) (i : α) : link P i ⊆ (V.erase i).powerset := by
  intro W h
  obtain ⟨X,x,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp (p (mem_filter.mp x).1)))

def Original (V : Finset α) (P : CubeFamily α) (q : α → ℝ) : Prop :=
  ∀ i ∈ V, 0 ≤ score V q (event V P i)

lemma necessary_original (w : FaceTest V P q) : Original V P q := by
  intro i hi
  have t := w i hi _ Subset.rfl (rising V P ∅ i)
  have g := model_score (A:=event V P i) (q:=q) hi (filter_subset ..) (rising V P ∅ i)
  rw [score,sum_congr (rfl : V = V) (fun j hj => congrArg (q j * ·)
    (model_mark (event_fit hi P) hj))] at g
  rw [score,g]
  exact sub_nonneg.mpr t

theorem original_price (p : P ⊆ V.powerset) (w : ∀ j ∈ V, 0 ≤ q j)
    (o : Original V P q) (hi : i ∈ V) (n : ∅ ∉ link P i) :
    q i ≤ ∑ W ∈ link P i, price q W := by
  apply local_bound (link_fit p i) n (fun j hj => w _ (mem_of_mem_erase hj))
  have s := o i hi
  rw [link_hit] at s
  have g : mark i (hit (V.erase i) (link P i)) = -(#(hit (V.erase i) (link P i)):ℝ) := by
    have t : ((hit (V.erase i) (link P i)).filter (i ∈ ·)) = ∅ :=
      eq_empty_of_forall_notMem fun X x =>
        (subset_erase.mp (hit_mem.mp (mem_filter.mp x).1).1).2 (mem_filter.mp x).2
    simp [mark_eq,t]
  rw [score,← add_sum_erase _ _ hi,g] at s
  rw [score]
  linarith only [s]

theorem chosen_price (f : FaceTest V P q) (w : ∀ j ∈ V, 0 ≤ q j) (hi : i ∈ V)
    (a : A ⊆ (V.erase i).powerset) (n : ∅ ∉ A)
    (b : ∀ Z ∈ link P i, ∃ W ∈ A, W ⊆ Z) :
    q i ≤ ∑ W ∈ A, price q W := by
  apply local_bound a n (fun j hj => w _ (mem_of_mem_erase hj))
  have g := f _ hi
  change SingleFace.Pays _ _ _ (event V P i) at g
  rw [link_hit] at g
  rw [← cost_eq hit_fit (hit_rising _ _)]
  exact g _ (refinement b) (hit_rising _ _)

end Frankl.FactorCosts
