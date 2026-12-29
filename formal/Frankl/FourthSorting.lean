module

public import Frankl.FourthMargins

/-!
# Weighted sums from bounds on all subsets of two adjacent sizes
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {d f : α → ℝ} {e b r t : ℝ} {k : ℕ}

/-- With a gap of at least one index there is a largest omitted value. -/
lemma top_exists (f : α → ℝ) (n : k < #V) :
    ∃ S ⊆ V, #S = k ∧ ∃ i ∈ V \ S,
      (∀ j ∈ S, f i ≤ f j) ∧ (∀ j ∈ V \ S, f j ≤ f i) := by
  induction k generalizing V with
  | zero =>
    obtain ⟨i,x,m⟩ := exists_max_image V f (card_pos.mp n)
    refine ⟨∅,empty_subset _,card_empty,i,by simpa using x,by simp,?_⟩
    simpa using m
  | succ k ih =>
    obtain ⟨j,x,m⟩ := exists_max_image V f (card_pos.mp (by omega))
    obtain ⟨S,w,s,i,y,a,b⟩ := ih (V:=V.erase j) (by have := card_erase_add_one x; omega)
    have ij := (mem_sdiff.mp y).1
    have u : V \ insert j S = V.erase j \ S := by
      ext
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    refine ⟨insert j S,insert_subset_iff.mpr ⟨x,w.trans (erase_subset ..)⟩,
      by rw [card_insert_of_notMem (fun h => notMem_erase j V (w h)),s],
      i,by rwa [u],?_,by rwa [u]⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|h
    · exact m _ (mem_of_mem_erase ij)
    exact a _ h

lemma pivot_sum (w : S ⊆ V) (p : ∀ i ∈ V, 0 ≤ d i) (q : ∀ i ∈ V, d i ≤ e)
    (a : ∀ j ∈ S, t ≤ f j) (z : ∀ j ∈ V \ S, f j ≤ t) :
    ∑ i ∈ V, d i * f i ≤ e * (∑ i ∈ S, f i) + ((∑ i ∈ V, d i) - #S*e)*t := by
  have a₁ : ∑ i ∈ S, d i * (f i - t) ≤ ∑ i ∈ S, e * (f i-t) :=
    sum_le_sum fun i x => mul_le_mul_of_nonneg_right (q _ (w x)) (sub_nonneg.mpr (a _ x))
  have b₁ : ∑ i ∈ V \ S, d i * (f i-t) ≤ 0 :=
    sum_nonpos fun i x => mul_nonpos_of_nonneg_of_nonpos (p _ (mem_sdiff.mp x).1)
      (sub_nonpos.mpr (z _ x))
  have v := sum_sdiff w (f:=fun i => d i * (f i-t))
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at a₁
  conv_rhs at v => simp only [mul_sub,sum_sub_distrib,← sum_mul]
  linarith only [a₁,b₁,v]



def Bounded (V : Finset α) (f : α → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∀ S ⊆ V, #S = k → ∑ i ∈ S, f i ≤ t

structure Weights (V : Finset α) (d : α → ℝ) (b e : ℝ) : Prop where
  pos : ∀ i ∈ V, 0 ≤ d i
  cap : ∀ i ∈ V, d i ≤ e
  total : ∑ i ∈ V, d i = b

theorem Weights.adjacent (w : Weights V d b e) (n : k < #V)
    (l : k*e ≤ b) (u : b ≤ (k+1:ℝ)*e)
    (h : Bounded V f k r) (g : Bounded V f (k+1) t) :
    ∑ i ∈ V, d i * f i ≤ ((k+1:ℝ)*e-b)*r + (b-k*e)*t := by
  obtain ⟨S,x,s,i,y,a,z⟩ := top_exists f n
  have q := pivot_sum x w.pos w.cap a z
  rw [s,w.total] at q
  have u₀ := mem_sdiff.mp y
  have v := g (insert i S) (insert_subset_iff.mpr ⟨u₀.1,x⟩)
    (by rw [card_insert_of_notMem u₀.2,s])
  rw [sum_insert u₀.2] at v
  linarith only [q,mul_le_mul_of_nonneg_left (h S x s) (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr l)]

theorem Weights.many (w : Weights V d b e) (n : k < #V)
    (v : 0 < k) (l : k*e ≤ b) (h : Bounded V f k (k*t)) :
    ∑ i ∈ V, d i * f i ≤ b*t := by
  obtain ⟨S,x,s,i,y,a,z⟩ := top_exists f n
  have q := pivot_sum x w.pos w.cap a z
  rw [s,w.total] at q
  have r := h S x s
  have j : (k:ℝ)*f i ≤ k*t := by
    have u := sum_le_sum a
    rw [sum_const,nsmul_eq_mul,s] at u
    exact u.trans r
  have a' : f i ≤ t := le_of_mul_le_mul_left j (by positivity)
  have u := (mem_sdiff.mp y).1
  linarith only [q,mul_le_mul_of_nonneg_left r ((w.pos _ u).trans (w.cap _ u)),
    mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr l)]


end Frankl.QuarterFC
