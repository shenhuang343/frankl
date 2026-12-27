module

public import Frankl.BlockTrace

/-!
# A finite kernel for private coordinate charges

This file constructs the weighted projection by induction. Dependent
columns, including identically zero columns, are allowed.
-/

@[expose] public section
noncomputable section
namespace Frankl.BlockKernel
open Finset BlockTrace
variable {I J : Type*} [Fintype I]
variable (p : I → ℝ)

def br (f g : I → ℝ) : ℝ := ∑ x, p x * (f x * g x)

lemma refl (f g : I → ℝ) : br p f g = br p g f := by
  exact sum_congr rfl fun _ _ => by ring

lemma sub (f g h : I → ℝ) (c : ℝ) :
    br p f (fun x => g x - c * h x) = br p f g - c * br p f h := by
  unfold br
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma degenerate (hp : ∀ i, 0 < p i) (f : I → ℝ)
    (h : br p f f = 0) : f = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg
    (s := univ) (f := fun i => p i * (f i * f i))
    (fun i _ => mul_nonneg (hp i).le (mul_self_nonneg _))).mp h
  ext i
  exact eq_zero_of_mul_self_eq_zero ((mul_eq_zero.mp (hz i (mem_univ _))).resolve_left (hp i).ne')

def extend (P : I → I → ℝ) (u : I → ℝ) (x y : I) : ℝ :=
  P x y + (u x / br p u u) * u y

lemma apply_extend (P : I → I → ℝ) (u f : I → ℝ) (x : I) :
    br p (extend p P u x) f =
      br p (P x) f + (u x / br p u u) * br p u f := by
  unfold extend br
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma trace_extend (P : I → I → ℝ) (u : I → ℝ) (hu : br p u u ≠ 0) :
    (∑ x, p x * extend p P u x x) = (∑ x, p x * P x x) + 1 := by
  have h : (∑ x, p x * extend p P u x x) =
      (∑ x, p x * P x x) + br p u u / br p u u := by
    unfold extend br
    rw [sum_div,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,div_self hu]

structure Kernel (s : Finset J) (f : J → I → ℝ) (P : I → I → ℝ) : Prop where
  symm : ∀ x y, P x y = P y x
  trace_bound : (∑ x, p x * P x x) ≤ (s.card : ℝ)
  fixed : ∀ j ∈ s, ∀ x, br p (P x) (f j) = f j x
  kill : ∀ h, (∀ j ∈ s, br p h (f j) = 0) → ∀ x, br p (P x) h = 0

theorem construct (hp : ∀ i, 0 < p i) (s : Finset J) (f : J → I → ℝ) :
    ∃ P, Kernel p s f P := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨fun _ _ => 0, fun _ _ => rfl, by simp, by simp, by simp [br]⟩
  | @insert i s hi ih =>
    by_cases hh : br p (f i) (f i) = 0
    · obtain ⟨P,hP⟩ := ih f
      refine ⟨P,hP.symm,?_,?_,?_⟩
      · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
        exact hP.trace_bound.trans (le_add_of_nonneg_right zero_le_one)
      · intro j hj x
        rcases mem_insert.mp hj with rfl|h
        · rw [degenerate p hp _ hh]
          simp [br]
        · exact hP.fixed j h x
      · intro g hg
        exact hP.kill g (fun j hj => hg j (mem_insert_of_mem hj))
    let u := f i
    let c (j : J) := br p u (f j) / br p u u
    let g (j : J) (x : I) := f j x - c j * u x
    have hu : br p u u ≠ 0 := hh
    obtain ⟨P,hP⟩ := ih g
    have ho (j : J) (_ : j ∈ s) : br p u (g j) = 0 := by
      unfold g c
      rw [sub, div_mul_cancel₀ _ hu, sub_self]
    have he := hP.kill u ho
    refine ⟨extend p P u,?_,?_,?_,?_⟩
    · intro x y
      unfold extend
      rw [hP.symm x y]
      ring
    · rw [trace_extend p P u hu,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left hP.trace_bound _
    · intro j hj x
      rw [apply_extend]
      rcases mem_insert.mp hj with h|h
      · subst j
        change br p (P x) u + u x / br p u u * br p u u = u x
        rw [he,div_mul_cancel₀ _ hu, zero_add]
      · have ht := hP.fixed j h x
        unfold g at ht
        rw [sub,he,mul_zero,sub_zero] at ht
        rw [ht]
        unfold c
        ring
    · intro h hz x
      have ha : br p h u = 0 := hz i (mem_insert_self _ _)
      have hb (j : J) (hj : j ∈ s) : br p h (g j) = 0 := by
        unfold g
        rw [sub,ha,hz j (mem_insert_of_mem hj),mul_zero,sub_zero]
      rw [apply_extend,hP.kill h hb,refl p u h,ha,mul_zero,zero_add]


theorem projector (hp : ∀ i, 0 < p i) {s : Finset J} {f : J → I → ℝ} {P : I → I → ℝ}
    (hP : Kernel p s f P) (x z : I) :
    ∑ y, p y * (P x y * P y z) = P x z := by
  classical
  have h₀ := (hp z).ne'
  let d (y : I) := if y = z then (1:ℝ) / p z else 0
  have h (j : J) (hj : j ∈ s) : br p (fun y => P z y - d y) (f j) = 0 := by
    have a : br p (P z) (f j) = f j z := hP.fixed j hj z
    have b : br p d (f j) = f j z := by
      simp [br,d,ite_mul,mul_ite]
      field_simp
    unfold br at *
    simp only [sub_mul,mul_sub,sum_sub_distrib,a,b,sub_self]
  have k := hP.kill _ h x
  have e : br p (P x) d = P x z := by
    simp [br,d,mul_ite]
    field_simp
  unfold br at k e
  simp only [mul_sub,sum_sub_distrib,e,sub_eq_zero] at k
  rw [← k]
  exact sum_congr rfl fun y _ => by rw [hP.symm y z]

variable [Fintype J]

theorem rank_bound (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    (w b : I → J → ℝ) (zero_charge : ∀ x i, w x i * b x i = 0)
    (s : Finset J) (hr : 0 < s.card)
    (affine : ∀ j, ∃ (c : ℝ) (a : J → ℝ), ∀ x,
      b x j = c + ∑ i ∈ s, a i * b x i) :
    (s.card + (1:ℝ)) * E p (W w b) ^ 2 ≤
    (s.card : ℝ) * E p (fun x y => W w b x y ^ 2) := by
  let q (i : J) := ∑ x, p x * b x i
  let f (i : J) (x : I) := b x i - q i
  obtain ⟨P,hP⟩ := construct p hp s f
  have hc (x : I) : ∑ y, p y * P x y = 0 := by
    have h1 (j : J) (_ : j ∈ s) : br p (fun _ => 1) (f j) = 0 := by
      simp only [br,f,one_mul,mul_sub,sum_sub_distrib,← sum_mul,ht,q,sub_self]
    simpa only [br,mul_one] using hP.kill _ h1 x
  have hfix (x : I) (i : J) (hi : i ∈ s) :
      ∑ y, p y * (P x y * b y i) = b x i - q i := by
    have h := hP.fixed i hi x
    simp only [br,f,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,hc,zero_mul,sub_zero] at h
    simpa only [← mul_assoc] using h
  have he (x : I) (j : J) : ∑ y, p y * (P x y * b y j) =
      b x j - ∑ y, p y * b y j := by
    obtain ⟨c,a,ha⟩ := affine j
    calc
      _ = c*(∑ y, p y * P x y) + ∑ i ∈ s, a i * (∑ y, p y * (P x y * b y i)) := by
        simp only [mul_sum]
        rw [sum_comm (s := s),← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        rw [ha y,mul_add,mul_sum,mul_add,mul_sum]
        congr 1
        · ring
        exact sum_congr rfl fun _ _ => by ring
      _ = ∑ i ∈ s, a i * (b x i - q i) := by
        rw [hc,mul_zero,zero_add]
        exact sum_congr rfl fun i hi => by rw [hfix x i hi]
      _ = _ := by
        simp only [ha, q,mul_sub,mul_add,mul_sum,sum_add_distrib,sum_sub_distrib,
          ← sum_mul,ht,one_mul,add_sub_add_left_eq_sub]
        rw [sum_comm (s := s) (t := univ)]
        congr 1
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  apply moment p _ P (fun x => (hp x).le) ht (by exact_mod_cast hr) rfl
    (zero p P hc) (price p P w b hP.symm he zero_charge)
  rw [trace p P (projector p hp hP) hP.symm]
  exact hP.trace_bound

end Frankl.BlockKernel
