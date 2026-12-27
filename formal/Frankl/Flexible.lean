module

public import Frankl.Credit

/-!
# Local tests for all incoming generator classes

The scalar R(j) is the remaining drop per generator of a class of
size j, for a fixed destination of size k. It may include a correction
for one distinguished coordinate. w is the omission weight there.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {X Y Z : Finset α} {i : α}

/-- The image on adding all the new coordinates recovers the source
generator by intersecting with its closure. -/
theorem gen_mono (A : CubeFamily α) (sub : X ⊆ Y) : #(gens A X) ≤ #(gens A Y) := by
  let f (y : Finset α) := y ∪ (Y \ X)
  have undo (y) (hy : y ∈ gens A X) : f y ∩ X = y := by
    ext j
    have e : j ∈ y → j ∈ X := fun h => (mem_gens.mp hy).1 h
    simp only [f,mem_inter,mem_union,mem_sdiff]
    tauto
  have inj : Set.InjOn f (↑(gens A X) : Set (Finset α)) := by
    intro x hx' y hy e
    rw [← undo x hx',← undo y hy,e]
  have into : (gens A X).image f ⊆ gens A Y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨inc,cl⟩ := mem_gens.mp hz
    refine mem_gens.mpr ⟨union_subset (inc.trans sub) sdiff_subset,?_⟩
    intro W hw le j hj
    by_cases inx : j ∈ X
    · exact cl W hw (subset_union_left.trans le) inx
    exact le (mem_union_right _ (mem_sdiff.mpr ⟨hj,inx⟩))
  have p := card_le_card into
  rwa [card_image_of_injOn inj] at p

/-- All comparisons are homogeneous in R and w. No ordered profile
of layers is assumed by this purely local test. -/
structure Fits (k : ℕ) (R : ℕ → ℝ) (w : ℝ) : Prop where
  sign : ∀ j : ℕ, 0 < j → j ≤ k → 0 ≤ R j
  alone : ∀ j h : ℕ, 0 < j → j * (2^h+1) ≤ k → 2*(h:ℝ)*w ≤ R j
  pair : ∀ j h t : ℕ, 0 < j → j ≤ t → j+t ≤ k → j*2^h ≤ k →
    ((k:ℝ)-t) * (2*(h:ℝ)*w) ≤ ((k:ℝ)-t)*R j + (t:ℝ)*R t

variable {k : ℕ} {R : ℕ → ℝ} {w : ℝ}

theorem Fits.raise (p : Fits k R w) {L : ℕ → ℝ}
    (inc : ∀ j, 0 < j → j ≤ k → R j ≤ L j) : Fits k L w := by
  refine ⟨fun j a b => (p.sign j a b).trans (inc j a b),?_,?_⟩
  · intro j h pos cap
    have le : j ≤ k := by rw [Nat.mul_add,Nat.mul_one] at cap; omega
    exact (p.alone j h pos cap).trans (inc j pos le)
  · intro j h t pos le add cap
    have tk : (t:ℝ) ≤ k := by exact_mod_cast (show t ≤ k by omega)
    exact (p.pair j h t pos le add cap).trans
      (add_le_add (mul_le_mul_of_nonneg_left (inc j pos (by omega)) (sub_nonneg.mpr tk))
        (mul_le_mul_of_nonneg_left (inc t (by omega) (by omega)) (by positivity)))

theorem Fits.group {ι : Type*} [DecidableEq ι] (p : Fits k R w) (T : Finset ι)
    (j h : ι → ℕ) (pos : ∀ x ∈ T, 0 < j x) (total : ∑ x ∈ T, j x ≤ k)
    (cap : ∀ x ∈ T, j x*2^h x ≤ k)
    {o : ι} (ho : o ∈ T) (zero : h o = 0) (top : ∀ x ∈ T, j x ≤ j o) :
    ∑ x ∈ T, (j x:ℝ)*(2*(h x:ℝ)*w) ≤ ∑ x ∈ T, (j x:ℝ)*R (j x) := by
  have eq : (j o:ℝ)*(2*(h o:ℝ)*w) = 0 := by simp [zero]
  rw [← sum_erase_add _ _ ho] at total ⊢
  rw [eq,add_zero,← sum_erase_add T (fun x => (j x:ℝ)*R (j x)) ho]
  let S := T.erase o
  have bound : ∑ x ∈ S, j x + j o ≤ k := total
  have tk : j o ≤ k := by omega
  have pay := p.sign _ (pos o ho) tk
  have nn : 0 ≤ (j o:ℝ)*R (j o) := mul_nonneg (by positivity) pay
  rcases S.eq_empty_or_nonempty with e|e
  · change ∑ x ∈ S, _ ≤ (∑ x ∈ S, _) + _
    simpa only [e,sum_empty,zero_add] using
      (show (0:ℝ) ≤ 0+(j o:ℝ)*R (j o) from by simpa using nn)
  have tk' : (j o:ℝ) < (k:ℝ) := by
    obtain ⟨x,hx⟩ := e
    have gt := (pos _ (mem_of_mem_erase hx)).trans_le
      (single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) hx)
    exact_mod_cast (show j o < k by omega)
  let d := (k:ℝ)-j o
  have all (x) (hx : x ∈ S) :
      d*((j x:ℝ)*(2*(h x:ℝ)*w)) ≤
      d*((j x:ℝ)*R (j x)) + (j x:ℝ)*((j o:ℝ)*R (j o)) := by
    have jt := single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) hx
    have xt := mem_of_mem_erase hx
    have q := p.pair (j x) (h x) (j o) (pos _ xt) (top _ xt) (by omega) (cap _ xt)
    have z := mul_le_mul_of_nonneg_left q (show 0 ≤ (j x:ℝ) by positivity)
    unfold d
    linarith
  have cmp := sum_le_sum all
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul] at cmp
  have le : ∑ x ∈ S, (j x:ℝ) ≤ d := by
    unfold d
    rw [le_sub_iff_add_le, ← Nat.cast_sum]
    exact_mod_cast bound
  apply le_of_mul_le_mul_left _ (show 0 < d from sub_pos.mpr tk')
  rw [mul_add]
  exact cmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le nn))


/-- Apply the two finite tests to any actual intersection-closed family. -/
theorem Fits.arrows (p : Fits #(gens A Z) R w)
    (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z) :
    ∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w) ≤
    ∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*R #(gens A X) := by
  by_cases row : Z.erase i ∈ A
  · obtain ⟨ho,c⟩ := arrow_empty hi row
    refine p.group _ (gens A · |>.card) (fun X => #(extra i X Z)) (fun x _ => gen_pos A x)
      (arrows_total hz i) ?_ ho c ?_
    · intro X hx
      exact (arrow_count hz hx).trans (card_filter_le _ _)
    · intro X hx
      have e := mem_arrows.mp hx
      have sub := (insert_subset_iff.mp (mem_gens.mp e.2.2).1).2
      exact gen_mono A (subset_erase.mpr ⟨sub,e.2.1⟩)
  · apply sum_le_sum
    intro X hx
    exact mul_le_mul_of_nonneg_left
      (p.alone _ _ (gen_pos A X) (arrow_count_extra h hz hx row)) (by positivity)

/-- Amount available on a marked edge after assigning the source
credit and distributing the unused part of the destination allowance. -/
def corrected (k : ℕ) (R g : ℕ → ℝ) (b : ℝ) (j : ℕ) : ℝ :=
  R j - g j + (b/(k:ℝ)-g k)

theorem Fits.marked (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z)
    {g : ℕ → ℝ} {b : ℝ} (reserve : (#(gens A Z):ℝ)*g #(gens A Z) ≤ b)
    (p : Fits #(gens A Z) (corrected #(gens A Z) R g b) w) :
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w)) +
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*g #(gens A X)) +
    (#(gens A Z):ℝ)*g #(gens A Z) ≤
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*R #(gens A X)) + b := by
  have z : 0 < (#(gens A Z):ℝ) := by exact_mod_cast gen_pos A Z
  have cmp := p.arrows h hz hi
  let T := Frankl.arrows A Z i
  have total : ∑ X ∈ T, (#(gens A X):ℝ) ≤ (#(gens A Z):ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast arrows_total hz i
  have nn : 0 ≤ b/(#(gens A Z):ℝ)-g #(gens A Z) :=
    sub_nonneg.mpr ((le_div_iff₀ z).mpr (by linarith))
  have left := mul_le_mul_of_nonneg_right total nn
  rw [mul_sub (#(gens A Z):ℝ),mul_div_cancel₀ _ z.ne'] at left
  simp only [corrected,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul] at cmp
  unfold T at left
  linarith

/-- If the tail preserves a fraction b of the full variation, take
the same fraction of the untruncated transfer across it. -/
theorem Fits.tail (k : ℕ) (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b) :
    Fits k (fun j => b*(1/(j:ℝ)-1/(k:ℝ))) (b/(k:ℝ)) := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · intro j hj le
    exact mul_nonneg hb (sub_nonneg.mpr (one_div_le_one_div_of_le
      (by exact_mod_cast hj) (by exact_mod_cast le)))
  · intro j h hj cap
    have jp : 0 < (j:ℝ) := by exact_mod_cast hj
    have z : (j:ℝ)*(2*(h:ℝ)+1) ≤ (k:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left j
        (Nat.add_le_add_right (twice_le_power h) 1)).trans cap
    field_simp
    linarith [mul_le_mul_of_nonneg_left z hb]
  · intro j h t hj le ht cap
    have jp : 0 < (j:ℝ) := by exact_mod_cast hj
    have tp : 0 < (t:ℝ) := by exact_mod_cast hj.trans_le le
    have kt : 0 ≤ (k:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast (show t ≤ k by omega))
    have z : (j:ℝ)*(2*(h:ℝ)) ≤ (k:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left j (twice_le_power h)).trans cap
    have cmp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z hb) kt
    field_simp
    linarith


def portion (a : ℕ → ℝ) (x : ℝ) (r : ℕ) : ℝ := min x (a r) - min x (a (r+1))

theorem portion_bounds {a : ℕ → ℝ} {r : ℕ} (step : a (r+1) ≤ a r) (x : ℝ) :
    0 ≤ portion a x r ∧ portion a x r ≤ a r - a (r+1) := by
  unfold portion
  constructor
  · exact sub_nonneg.mpr (min_le_min le_rfl step)
  rcases le_total x (a (r+1)) with h|h
  · rw [min_eq_left h, min_eq_left (h.trans step),sub_self]
    exact sub_nonneg.mpr step
  rw [min_eq_right h]
  exact sub_le_sub (min_le_right ..) le_rfl

theorem sum_portion {a : ℕ → ℝ} {x : ℝ} {j k : ℕ}
    (le : j ≤ k) (cap : x ≤ a j) :
    ∑ r ∈ Ico j k, portion a x r = max (x - a k) 0 := by
  have p := sum_Ico_sub (fun t => -min x (a t)) le
  simp only [neg_sub_neg] at p
  unfold portion
  rw [p,min_eq_left cap]
  rcases le_total x (a k) with h|h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- Each internal crossing pays both the base boundary deduction and
exactly the part assigned to the exits of that level. -/
theorem residual_identity {a : ℕ → ℝ} {x : ℝ} {j k : ℕ}
    (le : j ≤ k) (cap : x ≤ a j) :
    ∑ r ∈ Ico j k, (a r - a (r+1) + portion a x r) =
      a j - a k + max (x - a k) 0 := by
  have p := sum_Ico_sub (fun t => -a t) le
  simp only [neg_sub_neg] at p
  rw [sum_add_distrib,p,sum_portion le cap]

/-- A uniform tail bound for one source, including the possible
supplementary charge. A, B are sums over all orders at j. -/
theorem tail_budget {j k b A B g : ℝ} (hj : 0 < j)
    (budget : j*(A+B+g) ≤ 1-b) :
    b*(1/j-1/k) ≤ 1/j-1/k-(A-(1-b)/k+B)-g := by
  have h := (le_div_iff₀' hj).mpr budget
  have e : 1/j-1/k-(A-(1-b)/k+B)-g = 1/j-(A+B+g)-b/k := by ring
  rw [e]
  linarith [show (1-b)/j = 1/j-b/j by ring,
    show b*(1/j-1/k) = b/j-b/k by ring]

end Frankl
