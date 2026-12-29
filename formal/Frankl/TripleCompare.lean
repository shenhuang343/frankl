module

public import Frankl.TripleRegions

/-!
# The weighted inequality for a rising subset of a cube
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t q : ℝ} {g f : α → ℝ}

lemma reduce_prices (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j)
    (l : limit ≤ h) (v : Admissible h s) (nonempty : V.Nonempty)
    (s₀ : (∑ j ∈ V, g j) = s) (t₀ : (∑ j ∈ V, (g j)^2) = t)
    (sides : ∀ i ∈ V, ∃ a b, Admissible (h-g i) a ∧ Admissible (h+g i) b ∧
      s = g i+(a+b)/2)
    (sh : ∀ i ∈ V, (∀ j ∈ V, g j ≤ g i) → Shape h s t (g i))
    (der : ∀ i ∈ V, Bonus h s t (g i)) :
    (offset+q)*(1-h) ≤ bill V g f := by
  have u := (between v).2
  rcases le_total (2/3) h with hi|hi
  · have a := bill_floor p pos
    rw [s₀] at a
    have b := v.reflect.small (by linarith only [hi])
    have c := mul_le_mul_of_nonneg_right (p.self.trans (min_le_right ..)) (sub_nonneg.mpr u)
    unfold cap at c
    unfold offset limit at a
    unfold offset
    linarith only [a,b,c,u]
  have bnd (j) (x : j ∈ V) : g j ≤ h ∧ g j ≤ 1-h := by
    obtain ⟨_,_,a,b,_⟩ := sides j x
    exact ⟨by linarith only [(between a).1],by linarith only [(between b).2]⟩
  by_contra! z
  rcases three_losses p pos (fun j x => (bnd j x).1) u (fun j x => (bnd j x).2) z s₀ t₀
    with a|⟨i,x,b,n⟩|⟨i,x,n⟩
  · obtain ⟨j,w,m⟩ := exists_max_image V g nonempty
    exact no_even_loss l hi (sh _ w m) (der _ w) (a j w)
  · exact no_single_loss l hi (sh _ x (majority_max x pos (s₀.symm ▸ b))) (der _ x) b n
  obtain ⟨_,_,e,f₀,c⟩ := sides i x
  exact no_cap_loss l hi e f₀ c n

theorem price_test (p : P ⊆ V.powerset) (r : Rising V P) (v : V.Nonempty)
    (l : limit ≤ ((2:ℝ)^#V - #P) / 2^#V)
    (k : Prices V (fun j => mark j P/2^#V) f (((2:ℝ)^#V - #P) / 2^#V) q) :
    (offset+q)*#P ≤ cost V (fun j => offset+min cap (f j)) P := by
  have m : (0:ℝ) < 2^#V := by positivity
  have w := from_mark p r (h:=((2:ℝ)^#V-#P)/2^#V) (s:=total V P/2^#V)
    (div_mul_cancel₀ _ m.ne') (div_mul_cancel₀ _ m.ne')
  have u (i) (_x : i ∈ V) (y : ∀ j ∈ V, mark j P/2^#V ≤ mark i P/2^#V) :
      second V P ≤ mark i P * total V P := by
    rw [FinerFC.total,second,mul_sum]
    apply sum_le_sum
    intro j t
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right m).mp (y j t))
      (mark_nonneg p r t)
  have s₀ : ∑ j ∈ V, mark j P/2^#V = total V P/2^#V := by rw [← sum_div,FinerFC.total]
  have t₀ : ∑ j ∈ V, (mark j P/2^#V)^2 = second V P/(2^#V)^2 := by
    simp only [div_pow,← sum_div,second]
  have a := reduce_prices k (fun j t => div_nonneg (mark_nonneg p r t) m.le)
    l w v s₀ t₀ (fun _ x => (sections p r x).sides)
    (fun i x y => (sections p r x).normalize m w (mark_nonneg p r x) (u i x y) (second_moment p r))
    (fun _ x => bonus p r x)
  unfold bill at a
  simp_rw [← mul_div_assoc,← sum_div] at a
  rw [cost_eq p r,score]
  field_simp at a
  linarith only [a]


end Frankl.TripleFC
