module

public import Frankl.FourLevels

/-!
# A rational sufficient average using the four test weights
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {r a h : ℕ} {p : Plan}

noncomputable def score (p : Plan) (P : CubeFamily α) (a h : ℕ) (i : α) :=
  p.score (bit P a i) (DegreeBound.star P a h i)

noncomputable def flag (p : Plan) (P : CubeFamily α) (a h : ℕ) (i : α) :=
  p.flag (bit P a i) (DegreeBound.star P a h i)

noncomputable def due (p : Plan) (P : CubeFamily α) (a h : ℕ)
    (X : Finset α) (i : α) :=
  p.G (above P a h X)*flag p P a h i + p.W*bit P a i -
    p.U (bit P a i)*above P a h X - (score p P a h i)^2

lemma point_total (q : p.Valid) (u : p.a = (a:ℝ)) (P : CubeFamily α) (i : α) (h : ℕ) :
    p.D * (score p P a h i)^2 + #(P.filter (i ∈ ·))*p.unitPay - p.bill ≤
      ∑ X ∈ P with i ∈ X, due p P a h X i := by
  have b : bit P a i = 0 ∧ (#(P.filter (i ∈ ·)):ℝ) ≤ p.a ∨
      bit P a i = 1 ∧ p.a+1 ≤ (#(P.filter (i ∈ ·)):ℝ) := by
    rw [u]
    unfold bit
    split
    next w => exact Or.inr ⟨rfl,by exact_mod_cast w⟩
    next w => exact Or.inl ⟨rfl,by exact_mod_cast le_of_not_gt w⟩
  have e := q.point b (star_integer P a h i)
  have y : ∑ X ∈ P with i ∈ X, p.G (above P a h X) =
      #(P.filter (i ∈ ·))*p.G 0 + p.change*DegreeBound.star P a h i := by
    rw [DegreeBound.star]
    simp only [show ∀ X, p.G (above P a h X) = p.G 0+p.change*above P a h X from
      fun X => p.gamma _,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  simp only [due,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,
    nsmul_eq_mul,score,flag,y]
  unfold DegreeBound.star at e ⊢
  linarith only [e]

lemma affine (P : CubeFamily α) (a : ℕ) (X : Finset α) (f : ℝ → ℝ) :
    (∑ i ∈ X, f (bit P a i)) =
      #X*f 0 + (∑ i ∈ X, bit P a i)*(f 1-f 0) := by
  have u : ∀ i ∈ X, f (bit P a i) =
      f 0 + bit P a i*(f 1-f 0) := by
    intro i _
    rcases bit_cases P a i with t|t <;> rw [t] <;> ring
  rw [sum_congr rfl u,sum_add_distrib,sum_const,nsmul_eq_mul,sum_mul]

lemma edge_total (q : p.Valid) (g : p.k = r+1) (e : p.h = (h:ℝ))
    (P : CubeFamily α) (a : ℕ) (u : #X = r+1) :
    ∑ i ∈ X, due p P a h X i ≤ cross (score p P a h) X - p.A 0+p.h*p.W := by
  obtain ⟨m,eq⟩ := bit_count P a X
  have y : 0 ≤ above P a h X*(above P a h X-1) := by
    rw [above,eq]
    exact integer_gap m h
  have z : ∃ n : ℤ, (∑ i ∈ X, flag p P a h i) = n := by
    refine ⟨↑(#(X.filter fun i => p.t (bit P a i) < DegreeBound.star P a h i)),?_⟩
    simp only [flag,Plan.flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Int.cast_natCast]
  have s : ∃ j : ℤ, above P a h X = j :=
    ⟨(m:ℤ)-h,by rw [above,eq];push_cast;rfl⟩
  have v := q.edge_payment _ _ s y z
  have b : ∑ i ∈ X, score p P a h i =
      p.T (above P a h X)+(∑ i ∈ X, flag p P a h i) := by
    simp only [score,Plan.score,flag,sum_add_distrib,affine P a X p.value,p.value_one,
      p.value_zero,u,Nat.cast_add,Nat.cast_one,Plan.T,above,g,e]
    ring
  rw [show p.h+above P a h X = ∑ i ∈ X, bit P a i by rw [above,e];ring,g] at v
  simp only [due,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    affine P a X p.U,u,Nat.cast_add,Nat.cast_one,cross,b,squares]
  linarith only [v]

lemma total (s : P ⊆ V.powerset) (f : Uniform P r)
    (q : p.Valid) (g : p.k = r+1) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) :
    p.D * squares (score p P a h) V + #P*p.rate ≤
      #V*p.bill + ∑ X ∈ P, cross (score p P a h) X := by
  have b := sum_le_sum (s:=V) fun i _ => point_total q u P i h
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,degree_total s f,
    sum_const,nsmul_eq_mul,incidence s (due p P a h)] at b
  have c := sum_le_sum (s:=P) fun X z => edge_total q g e P a (f X z)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at c
  rw [Plan.rate,g,squares]
  linarith only [b,c]

theorem complete (v : V.Nonempty) (s : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 3 ≤ r) (q : p.Valid) (ratio : 3*(p.y+1) ≤ 4*p.x)
    (g : p.k = r+1) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) (d : p.D = den r)
    (m : #V*p.bill ≤ #P*p.rate) : FC V P := by
  have t : ∀ i, p.x ≤ score p P a h i ∧ score p P a h i ≤ p.y+1 :=
    fun i => q.range (bit_cases P a i) _
  obtain ⟨i,hi⟩ := v
  have y := q.pos.trans_le (t i).1
  refine rayleigh_uniform s l ⟨i,hi,y.ne'⟩ (by omega) f ?_ ?_
  · intro X _ _
    refine ⟨fun j _ => q.pos.le.trans (t j).1,?_⟩
    intro j _ k _
    linarith only [ratio,(t j).2,(t k).1]
  rw [← d]
  linarith only [m,total s f q g u e]

end Frankl.FourLevels
