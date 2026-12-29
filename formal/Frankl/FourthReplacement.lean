module

public import Frankl.FourthSorting

/-!
# Retaining subset bounds when a price attains one
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {f g : α → ℝ} {c R z : ℝ} {n k : ℕ}

def Series (V : Finset α) (f : α → ℝ) (n : ℕ) (R : ℝ) : Prop :=
  ∀ S ⊆ V, 1 ≤ #S → #S ≤ n → ((2:ℝ)^#S-1) * (∑ i ∈ S, f i) ≤ #S * R

omit [DecidableEq α] in
lemma Series.one (p : Series V f n R) (a : 1 ≤ n) (hi : i ∈ V) : f i ≤ R := by
  simpa [show (2:ℝ)-1=1 by norm_num] using p {i} (singleton_subset_iff.mpr hi) (by simp) (by simpa using a)

lemma Series.change (p : Series V f n R) (a : 0 ≤ R) (b : 0 ≤ c)
    (m : ∀ S ⊆ V, #S < n → ∑ i ∈ S, f i ≤ c)
    (v : ∀ i ∈ V, g i ≤ f i ∨ g i ≤ -c) : Series V g n R := by
  intro S w l u
  have d : 0 ≤ (2:ℝ)^#S-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  by_cases y : ∀ i ∈ S, g i ≤ f i
  · exact (mul_le_mul_of_nonneg_left (sum_le_sum y) d).trans (p S w l u)
  push Not at y
  obtain ⟨i,hi,lt⟩ := y
  let T := S.filter fun j => g j ≤ f j
  have h : T ⊆ S := filter_subset ..
  have r : i ∈ S \ T := mem_sdiff.mpr ⟨hi,fun t => lt.not_ge (mem_filter.mp t).2⟩
  have t : #T < n := lt_of_lt_of_le (card_lt_card ⟨h,fun s => (mem_sdiff.mp r).2 (s hi)⟩) u
  have a₀ : ∑ j ∈ T, g j ≤ c :=
    (sum_le_sum (fun _ x => (mem_filter.mp x).2)).trans (m T (h.trans w) t)
  have a₁ (j) (x : j ∈ S \ T) : g j ≤ -c := by
    obtain ⟨z,q⟩ := mem_sdiff.mp x
    exact (v j (w z)).resolve_left (fun y => q (mem_filter.mpr ⟨z,y⟩))
  have v₀ : ∑ j ∈ (S \ T).erase i, g j ≤ 0 :=
    sum_nonpos fun _ x => (a₁ _ (mem_of_mem_erase x)).trans (neg_nonpos.mpr b)
  have q : ∑ j ∈ S, g j ≤ 0 := by
    rw [← sum_sdiff h,← add_sum_erase _ _ r]
    linarith only [v₀,a₁ _ r,a₀]
  exact (mul_nonpos_of_nonneg_of_nonpos d q).trans (mul_nonneg (Nat.cast_nonneg _) a)

theorem Series.regular (p : Series V f 4 R) (a : 0 ≤ R) (b : z+R=1/4)
    (h : ∀ i ∈ V, f i ≤ z)
    (v : ∀ i ∈ V, g i ≤ f i ∨ g i ≤ -(1/6)) : Series V g 4 R := by
  refine p.change a (by norm_num) ?_ v
  intro S w u
  have r : ∑ i ∈ S, f i ≤ #S*z := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (fun i x => h _ (w x))
  by_cases e : #S = 0
  · simp [card_eq_zero.mp e]
  have q := p S w (by omega) u.le
  rcases (show #S=1 ∨ #S=2 ∨ #S=3 by omega) with j|j|j <;>
    norm_num [j] at r q <;> linarith only [b,q,r]

theorem Series.shifted (p : Series V f 3 R) (a : 0 ≤ R)
    (v : ∀ i ∈ V, g i ≤ f i ∨ g i ≤ -R) : Series V g 3 R := by
  refine p.change a a ?_ v
  intro S w u
  by_cases e : #S = 0
  · simpa [card_eq_zero.mp e] using a
  have q := p S w (by omega) (by omega)
  rcases (show #S=1 ∨ #S=2 by omega) with j|j <;>
    norm_num [j] at q <;> linarith only [a,q]



omit [DecidableEq α] in
lemma Series.bound (p : Series V f n R) (l : 1 ≤ k) (u : k ≤ n) :
    Bounded V f k (k * (R/((2:ℝ)^k-1))) := by
  intro S w e
  have a := p S w (by omega) (by omega)
  rw [e,mul_comm] at a
  rw [← mul_div_assoc,le_div_iff₀ (by
    exact sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))]
  exact a

omit [DecidableEq α] in
lemma Series.both (p : Series V f n R) (l : 1 ≤ k) (u : k ≤ n)
    (a : ∀ i ∈ V, f i ≤ z) :
    Bounded V f k (k * min z (R/((2:ℝ)^k-1))) := by
  intro S w e
  rcases le_total z (R/((2:ℝ)^k-1)) with h|h
  · rw [min_eq_left h,← e,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ x => a _ (w x))
  rw [min_eq_right h]
  exact p.bound l u S w e


end Frankl.QuarterFC
