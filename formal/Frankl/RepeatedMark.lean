module

public import Frankl.CriticalSystem

/-!
# A shared direction makes the local bound strict
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma strict_bias {b z m R : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (hm : z < m) (hr : 1 < R) (p : R*z ≤ m-b) :
    (b+z)/(m-z) < b/m + 1/(R-1) := by
  have a : 0 < m := hz.trans_lt hm
  have d : 0 < R-1 := sub_pos.mpr hr
  have e : 0 < m-z := sub_pos.mpr hm
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p (add_nonneg a.le hb.le),sq_pos_of_pos hb,
    mul_nonneg hz hb.le]

lemma strict_step (a : P ⊆ V.powerset) (e : ∅ ∉ P) (h : j ∈ W) (s : W ⊆ V)
    (p : 0 < mark j (hit V P)) :
    rate V (insert W P) j < rate V P j + toll W j := by
  have k := hit_nonempty (insert_subset (mem_powerset.mpr s) a)
    (show ∅ ∉ insert W P by
      rw [mem_insert]
      exact not_or.mpr ⟨(ne_empty_iff_nonempty.mpr ⟨j,h⟩).symm,e⟩)
  have m : (#(hit V (insert W P)):ℝ) + #(miss (hit V P) W) = #(hit V P) := by
    rw [hit_remove]
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun X => Disjoint X W) (hit V P))
  have g : 0 < (#(hit V (insert W P)):ℝ) := by exact_mod_cast card_pos.mpr k
  rw [rate,rate,toll,ite_eq_left h,loss_identity h,eq_sub_of_add_eq m]
  exact strict_bias p (Nat.cast_nonneg _)
    (by linarith only [m,g]) (one_lt_pow₀ (by norm_num)
      (ne_of_gt (card_pos.mpr ⟨j,h⟩))) (loss_bound (hit_rising V P) hit_fit s h)

lemma toll_pos (h : j ∈ W) : 0 < toll W j := by
  rw [toll,ite_eq_left h]
  exact div_pos zero_lt_one (sub_pos.mpr
    (one_lt_pow₀ (by norm_num) (card_pos.mpr ⟨j,h⟩).ne'))

theorem strict_rate (a : P ⊆ V.powerset) (e : ∅ ∉ P) (h : j ∈ V)
    (x : X ∈ P) (y : Y ∈ P) (u : j ∈ X) (v : j ∈ Y) (d : X ≠ Y) :
    rate V P j < ∑ W ∈ P, toll W j := by
  have p := (erase_subset X P).trans a
  have b : ∅ ∉ P.erase X := fun z => e (mem_of_mem_erase z)
  have k : 0 < ∑ W ∈ P.erase X, toll W j := by
    refine lt_of_lt_of_le (toll_pos v) (single_le_sum (f:=fun W => toll W j) (fun W _ => ?_)
      (mem_erase.mpr ⟨d.symm,y⟩))
    by_cases w : j ∈ W
    · exact (toll_pos w).le
    simp [toll,w]
  rw [← sum_erase_add _ _ x]
  rcases (nonneg_mark (hit_rising V (P.erase X)) hit_fit h).eq_or_lt with l|l
  · have g := step_bias p b u (mem_powerset.mp (a x))
    rw [insert_erase x] at g
    refine g.trans_lt (add_lt_add_left ?_ _)
    rwa [rate,← l,zero_div]
  have g := strict_step p b u (mem_powerset.mp (a x)) l
  rw [insert_erase x] at g
  exact g.trans_le (add_le_add_left (rate_bound p b h) _)


variable {q : α → ℝ} {r : ℕ}

theorem strict_cost (a : P ⊆ V.powerset) (e : ∅ ∉ P) (w : ∀ j ∈ V, 0 < q j)
    (h : j ∈ V) (x : X ∈ P) (y : Y ∈ P) (u : j ∈ X) (v : j ∈ Y) (d : X ≠ Y) :
    score V q (hit V P) / #(hit V P) < ∑ W ∈ P, price q W := by
  calc
    _ = ∑ j ∈ V, q j * rate V P j := by simp only [score,rate,sum_div,mul_div_assoc]
    _ < ∑ j ∈ V, q j * (∑ W ∈ P, toll W j) := sum_lt_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (rate_bound a e hj) (w j hj).le)
        ⟨j,h,mul_lt_mul_of_pos_left (strict_rate a e h x y u v d) (w j h)⟩
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun W h => toll_sum (mem_powerset.mp (a h)) q

theorem cost_of_link (p : P ⊆ V.powerset)
    (o : Original V P q) (hi : i ∈ V) (n : ∅ ∉ link P i) :
    q i ≤ score (V.erase i) q (hit (V.erase i) (link P i)) /
      #(hit (V.erase i) (link P i)) := by
  apply (le_div_iff₀ (show (0:ℝ) < #(hit (V.erase i) (link P i)) by
    exact_mod_cast card_pos.mpr (hit_nonempty (link_fit p i) n))).mpr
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

theorem sum_of_prices (u : Uniform P r) (z : 0 < r) (t : Tight V P r q)
    (hi : i ∈ V) : ∑ X ∈ link P i, price q X = q i := by
  have b : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) z.ne')
  rw [sum_congr (rfl : link P i = link P i) (g:=fun W =>
    (∑ j ∈ W, q j)/((2:ℝ)^r-1)) (fun W h => by rw [FactorCosts.price,size_on_link u h]),
    FactorCosts.link,sum_image (erase_inj P i),← sum_div,div_eq_iff b.ne',mul_comm]
  exact t i hi

theorem linear_if_tight (f : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (w : ∀ j ∈ V, 0 < q j) (o : Original V P q) (t : Tight V P r q) :
    SimpleLinks V P := by
  intro i hi j hj
  rw [card_le_one]
  intro X x Y y
  obtain ⟨a,b⟩ := mem_filter.mp x
  obtain ⟨k,l⟩ := mem_filter.mp y
  by_contra d
  have n : ∅ ∉ link P i := by
    intro s
    have e := size_on_link u s
    rw [card_empty] at e
    exact z.ne e
  have h := (cost_of_link f o hi n).trans_lt
    (strict_cost (link_fit f i) n (fun v r => w _ (mem_of_mem_erase r)) hj a k b l d)
  rw [sum_of_prices u z t hi] at h
  exact lt_irrefl _ h

end Frankl.Critical
