module

public import Frankl.Reserve

/-!
# Assigning exit deductions to the last layers

For a source of size j and a destination of size k use u=j/k and r=k/ℓ.
Amounts are per source class, so the part of the exit budget crossing
the destination is (min(r*u,(1-r*u)₊)-u)₊.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

def lateDrop (u r : ℝ) : ℝ :=
  drop u r - max (min (r*u) (max (1-r*u) 0) - u) 0

def lateTau (r : ℝ) : ℝ :=
  min (tau r) (max (5/4 - r/2 + max (1-3*r/4) 0) 0)

theorem lateTau_bounds (r : ℝ) : 0 ≤ lateTau r ∧ lateTau r ≤ 1 := by
  unfold lateTau tau
  constructor
  · exact le_min (le_min zero_le_one (le_max_right ..)) (le_max_right ..)
  · exact (min_le_left ..).trans (min_le_left ..)

theorem lateTau_anti : Antitone lateTau := by
  intro r t h
  unfold lateTau tau
  exact min_le_min (min_le_min le_rfl (max_le_max (by linarith) le_rfl))
    (max_le_max (add_le_add (by linarith) (max_le_max (by linarith) le_rfl)) le_rfl)

theorem lateTau_small {r : ℝ} (h : r ≤ 1) : lateTau r = 1 := by
  have e := (lateTau_bounds r).2
  refine le_antisymm e ?_
  unfold lateTau tau
  apply le_min (le_min le_rfl (le_max_of_le_left (by linarith)))
  apply le_max_of_le_left
  linarith [le_max_left (1-3*r/4) (0 : ℝ)]

theorem lateDrop_small {u r : ℝ} (h : r ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    lateDrop u r = 1-u := by
  have le := mul_le_mul_of_nonneg_right h hu
  unfold lateDrop drop
  rw [max_eq_left (by linarith : 0 ≤ 1-r*u),
    max_eq_left (by linarith : 0 ≤ 1-r),
    max_eq_right (sub_nonpos.mpr ((min_le_left ..).trans (by linarith : r*u ≤ u)))]
  ring

theorem lateDrop_basic {u r : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) :
    0 ≤ lateDrop u r ∧ 1-(2*r-1)*u ≤ lateDrop u r ∧
    min u (1-r*u) ≤ lateDrop u r := by
  unfold lateDrop drop
  rw [max_eq_right (sub_nonpos.mpr hr), mul_zero, sub_zero]
  let w := max (1-r*u) 0
  have w1 : 1-r*u ≤ w := le_max_left ..
  have w0 : 0 ≤ w := le_max_right ..
  have ru := mul_le_mul_of_nonneg_right hr hu
  have er : max (min (r*u) w-u) 0 ≤ r*u-u :=
    max_le (sub_le_sub (min_le_left _ _) le_rfl) (by linarith)
  have sw : max (min (r*u) w-u) 0 ≤ max (w-u) 0 :=
    max_le_max (sub_le_sub (min_le_right _ _) le_rfl) le_rfl
  change 0 ≤ w - max (min (r*u) w-u) 0 ∧
    1-(2*r-1)*u ≤ w - max (min (r*u) w-u) 0 ∧
    min u (1-r*u) ≤ w - max (min (r*u) w-u) 0
  refine ⟨?_, by linarith, ?_⟩
  · exact sub_nonneg.mpr (sw.trans (max_le (by linarith) w0))
  · rcases le_total u w with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)] at sw
      exact (min_le_left ..).trans (by linarith : u ≤ _)
    · rw [max_eq_right (sub_nonpos.mpr h)] at sw
      exact (min_le_right ..).trans (by linarith : 1-r*u ≤ _)

theorem lateDrop_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (r : ℝ) :
    0 ≤ lateDrop u r := by
  rcases le_total r 1 with h|h
  · rw [lateDrop_small h hu hu']
    exact sub_nonneg.mpr hu'
  exact (lateDrop_basic h hu).1


private theorem late_half {t r : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (ht' : 2*t ≤ 1) :
    1-r/2 ≤ lateDrop t r := by
  have ⟨_,lo,mi⟩ := lateDrop_basic hr ht
  rcases le_total t (1-r/2) with h|h
  · have le := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*r-1 by linarith)
    nlinarith [sq_nonneg (r-1)]
  · exact (le_min h (by nlinarith)).trans mi

private theorem direct_lower {s t r : ℝ} (hr : 1 ≤ r)
    (ht : 0 ≤ t) (half : 2*s ≤ 1) (add : s+t ≤ 1) :
    1-r+r*s ≤ lateDrop t r := by
  rcases le_total (2*t) 1 with h|h
  · have l := late_half hr ht h
    nlinarith
  · have ⟨_,_,a⟩ := lateDrop_basic hr ht
    apply le_trans _ a
    apply le_min <;> nlinarith

private theorem alone_late {s w r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hs : 0 ≤ s) (small : 3*s ≤ 1) (le : w ≤ 1-s) :
    w * lateTau r ≤ lateDrop s r := by
  have lo := (lateDrop_basic hr hs).2.1
  have ht := (lateTau_bounds r).1
  have hb : lateTau r ≤ 2-r := by
    unfold lateTau tau
    rw [max_eq_left (sub_nonneg.mpr hr')]
    exact (min_le_left ..).trans (min_le_right ..)
  have one : 0 ≤ 1-s := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right le ht)
  apply le_trans (mul_le_mul_of_nonneg_left hb one)
  nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 1-3*s by linarith)]

theorem late_single {s w : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (le : w ≤ 1-s) (small : w = 0 ∨ 3*s ≤ 1) (r : ℝ) :
    w * lateTau r ≤ lateDrop s r := by
  have pos := lateDrop_nonneg hs hs' r
  rcases small with h|h
  · simpa [h] using pos
  rcases le_total r 1 with lo|hi
  · rw [lateTau_small lo, lateDrop_small lo hs hs', mul_one]
    exact le
  rcases le_total r 2 with mid|big
  · exact alone_late hi mid hs h le
  have z := lateTau_bounds r
  have p : lateTau r ≤ 0 :=
    (min_le_left ..).trans ((min_le_right ..).trans
      (max_le (sub_nonpos.mpr big) le_rfl))
  rw [le_antisymm p z.1, mul_zero]
  exact pos

theorem late_one {s t r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (half : 2*s ≤ 1) (add : s+t ≤ 1) :
    2*s*lateTau r ≤ lateDrop s r + lateDrop t r := by
  have z := (lateDrop_basic hr ht).1
  rcases le_total (3*s) 1 with small|large
  · have p := alone_late hr hr' hs small (show 2*s ≤ 1-s by linarith)
    linarith
  · have left := (lateDrop_basic hr hs).2.2
    have right := direct_lower hr ht half add
    have hb : lateTau r ≤ 2-r := by
      unfold lateTau tau
      rw [max_eq_left (sub_nonneg.mpr hr')]
      exact (min_le_left ..).trans (min_le_right ..)
    apply le_trans (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*s by linarith))
    rcases le_total s (1-r*s) with h|h
    · rw [min_eq_left h] at left
      nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 3*s-1 by linarith)]
    · rw [min_eq_right h] at left
      nlinarith [mul_nonneg (show 0 ≤ 2-r by linarith) (show 0 ≤ 1-2*s by linarith)]

theorem late_two {s t r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (four : 4*s ≤ 1) (add : s+t ≤ 1) :
    4*s*lateTau r ≤ lateDrop s r + lateDrop t r := by
  have right := direct_lower hr ht (by linarith : 2*s ≤ 1) add
  have z := (lateDrop_basic hr ht).1
  have left := (lateDrop_basic hr hs).2.1
  have low : 0 ≤ 5/4-r/2+max (1-3*r/4) 0 :=
    by linarith [le_max_right (1-3*r/4) (0:ℝ)]
  have hb : lateTau r ≤ 5/4-r/2+max (1-3*r/4) 0 := by
    unfold lateTau
    rw [max_eq_left low]
    exact min_le_right ..
  apply le_trans (mul_le_mul_of_nonneg_right four (lateTau_bounds r).1)
  rw [one_mul]
  apply le_trans hb
  rcases le_total 0 (1-3*r/4) with h|h
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 1-4*s by linarith)]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (show 0 ≤ 2*r-1 by linarith) (show 0 ≤ 1-4*s by linarith)]


theorem strict_twice {n : ℕ} (hn : 3 ≤ n) : 2*n+1 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- The only case requiring the new, smaller factor is h=2. -/
theorem late_pair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (add : s+t ≤ 1)
    (h : ℕ) (cap : (2:ℝ)^h*s ≤ 1) {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) :
    2*(h:ℝ)*s*lateTau r ≤ lateDrop s r + lateDrop t r := by
  have pos := (lateDrop_basic hr ht).1
  match h with
  | 0 => simp only [Nat.cast_zero, mul_zero, zero_mul]
         exact add_nonneg (lateDrop_basic hr hs).1 pos
  | 1 => norm_num at cap ⊢
         exact late_one hr hr' hs ht cap add
  | 2 => norm_num at cap ⊢
         exact late_two hr hr' hs ht cap add
  | h+3 =>
    have c : 2*((h+3:ℕ):ℝ)+1 ≤ (2:ℝ)^(h+3) :=
      by exact_mod_cast strict_twice (n:=h+3) (by omega)
    have cm := (mul_le_mul_of_nonneg_right c hs).trans cap
    have large : 3 ≤ ((h+3:ℕ):ℝ) := by norm_num
    have le : 2*((h+3:ℕ):ℝ)*s ≤ 1-s := by linarith
    have small : 3*s ≤ 1 := by nlinarith
    exact (alone_late hr hr' hs small le).trans (le_add_of_nonneg_right pos)

/-- Three or more incoming groups have enough slack to use the original
factor, so only the two-group case needs the detailed estimates. -/
theorem late_group {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (u : ι → ℝ) (k : ι → ℕ) (h0 : ∀ x ∈ T, 0 ≤ u x)
    (hu : ∑ x ∈ T, u x ≤ 1) (cap : ∀ x ∈ T, (2:ℝ)^k x * u x ≤ 1)
    {o : ι} (ho : o ∈ T) (zero : k o = 0) (r : ℝ) :
    ∑ x ∈ T, (2*(k x:ℝ)*u x) * lateTau r ≤ ∑ x ∈ T, lateDrop (u x) r := by
  have le (x) (hx : x ∈ T) := (single_le_sum h0 hx).trans hu
  let w (x) := 2*(k x:ℝ)*u x
  have upper (x) (hx : x ∈ T) : w x ≤ 1 := by
    have b : 2*(k x:ℝ) ≤ (2:ℝ)^k x := by exact_mod_cast twice_le_power (k x)
    exact (mul_le_mul_of_nonneg_right b (h0 x hx)).trans (cap x hx)
  have z : w o = 0 := by simp [w,zero]
  have pos : 0 ≤ ∑ x ∈ T, lateDrop (u x) r :=
    sum_nonneg (fun x hx => lateDrop_nonneg (h0 x hx) (le x hx) r)
  change ∑ x ∈ T, w x * lateTau r ≤ _
  by_cases low : r ≤ 1
  · have old := grouped_drop _ _ _ h0 hu upper ho z r
    have eq : ∑ x ∈ T, lateDrop (u x) r = ∑ x ∈ T, drop (u x) r := by
      apply sum_congr rfl
      intro x hx
      unfold lateDrop
      have le' : r*u x ≤ u x := by nlinarith [h0 x hx]
      rw [max_eq_right (sub_nonpos.mpr ((min_le_left ..).trans le')), sub_zero]
    rw [lateTau_small low, eq]
    unfold tau at old
    rw [min_eq_left (le_max_of_le_left (by linarith : 1 ≤ 2-r))] at old
    exact old
  by_cases high : 2 ≤ r
  · have mx : lateTau r ≤ 0 :=
      (min_le_left ..).trans ((min_le_right ..).trans (max_le (by linarith) le_rfl))
    rw [le_antisymm mx (lateTau_bounds r).1]
    simpa using pos
  have hr : 1 ≤ r := le_of_not_ge low
  have hr' : r ≤ 2 := le_of_not_ge high
  have total : ∑ x ∈ T, w x ≤ (#T:ℝ)-1 := by
    have p := sum_le_sum (s:=T.erase o) fun x hx => upper x (mem_of_mem_erase hx)
    rw [← sum_erase_add _ _ ho, z, add_zero]
    rw [sum_const, nsmul_eq_mul, mul_one,card_erase_of_mem ho,
      Nat.cast_sub (card_pos.mpr ⟨o,ho⟩), Nat.cast_one] at p
    exact p
  rw [← sum_mul]
  have mul := mul_le_mul_of_nonneg_right total (lateTau_bounds r).1
  by_cases one : #T ≤ 1
  · have p : (#T : ℝ) ≤ 1 := by exact_mod_cast one
    exact mul.trans ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p)
      (lateTau_bounds r).1).trans pos)
  by_cases two : #T = 2
  · have c : #(T.erase o) = 1 := by rw [card_erase_of_mem ho,two]
    obtain ⟨x,hx⟩ := card_eq_one.mp c
    have xt := mem_of_mem_erase (show x ∈ T.erase o by rw [hx]; simp)
    rw [← sum_erase_add _ _ ho, hx, sum_singleton] at hu ⊢
    rw [z, add_zero, ← sum_erase_add _ _ ho, hx, sum_singleton]
    exact late_pair (h0 x xt) (h0 o ho) hu (k x) (cap x xt) hr hr'
  have many : (3:ℝ) ≤ #T := by exact_mod_cast (show 3 ≤ #T by omega)
  have floor := sum_le_sum (s:=T) fun x hx => (lateDrop_basic hr (h0 x hx)).2.1
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at floor
  have hb : lateTau r ≤ 2-r := by
    unfold lateTau tau
    rw [max_eq_left (sub_nonneg.mpr hr')]
    exact (min_le_left ..).trans (min_le_right ..)
  have one' : 0 ≤ (#T:ℝ)-1 := by linarith
  apply le_trans (mul.trans (mul_le_mul_of_nonneg_left hb one'))
  apply le_trans _ floor
  nlinarith [mul_nonneg (sub_nonneg.mpr many) (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 2*r-1)]


variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {Z : Finset α} {i : α}

/-- All incoming arrows with one destination pay the adjusted transfer.
Here k is the cardinality of its generator class, and r=k/ℓ. -/
theorem arrows_late (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z) (r : ℝ) :
    ∑ X ∈ arrows A Z i, (2*(#(extra i X Z) : ℝ)*sizeRatio A Z X)*lateTau r ≤
    ∑ X ∈ arrows A Z i, lateDrop (sizeRatio A Z X) r := by
  have pos : (0:ℝ) < #(gens A Z) := by exact_mod_cast gen_pos A Z
  have nonneg (X) (_ : X ∈ arrows A Z i) : 0 ≤ sizeRatio A Z X := by
    unfold sizeRatio
    positivity
  have total : ∑ X ∈ arrows A Z i, sizeRatio A Z X ≤ 1 := by
    simp only [sizeRatio, ← sum_div]
    rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast arrows_total hz i
  by_cases row : Z.erase i ∈ A
  · obtain ⟨ho,c⟩ := arrow_empty hi row
    refine late_group _ _ (fun X => #(extra i X Z)) nonneg total ?_ ho (by simp [c]) r
    intro X hx
    have ca := (arrow_count hz hx).trans (card_filter_le _ _)
    rw [sizeRatio, ← mul_div_assoc, div_le_iff₀ pos, one_mul, mul_comm]
    exact_mod_cast ca
  · apply sum_le_sum
    intro X hx
    have hc := arrow_count_extra h hz hx row
    have ub := (single_le_sum nonneg hx).trans total
    have z : (2*(#(extra i X Z) : ℝ)+1)*sizeRatio A Z X ≤ 1 := by
      have c := Nat.add_le_add_right (twice_le_power #(extra i X Z)) 1
      have p := (Nat.mul_le_mul_left #(gens A X) c).trans hc
      rw [Nat.mul_comm] at p
      rw [sizeRatio, ← mul_div_assoc, div_le_iff₀ pos, one_mul]
      exact_mod_cast p
    apply late_single (nonneg _ hx) ub (by linarith) _ r
    by_cases e : #(extra i X Z) = 0
    · left; simp [e]
    right
    have big : (1:ℝ) ≤ #(extra i X Z) := by exact_mod_cast (show 1 ≤ #(extra i X Z) by omega)
    nlinarith [nonneg X hx]

end Frankl
