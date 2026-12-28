module

public import Frankl.DegreePlan

/-!
# Summing the corrected star and edge inequalities over a uniform system
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {p : DegreePlan}

noncomputable def above (P : CubeFamily α) (a h : ℕ) (X : Finset α) : ℝ :=
  (∑ i ∈ X, bit P a i) - h

noncomputable def star (P : CubeFamily α) (a h : ℕ) (i : α) : ℝ :=
  ∑ X ∈ P with i ∈ X, above P a h X

noncomputable def corrected (p : DegreePlan) (P : CubeFamily α) (a h : ℕ) (i : α) :=
  p.test (bit P a i) (star P a h i)

noncomputable def charge (p : DegreePlan) (P : CubeFamily α) (a h : ℕ)
    (X : Finset α) (i : α) :=
  2*(p.mid+above P a h X)*corrected p P a h i - (corrected p P a h i)^2 -
    p.extra (bit P a i)*above P a h X + (1+p.fee)*bit P a i

lemma bit_cases (P : CubeFamily α) (a : ℕ) (i : α) :
    bit P a i = 0 ∨ bit P a i = 1 := by
  unfold bit
  split <;> simp

lemma star_integer (P : CubeFamily α) (a h : ℕ) (i : α) : ∃ m : ℤ, star P a h i = m := by
  choose m g using bit_count P a
  refine ⟨∑ X ∈ P with i ∈ X, ((m X:ℤ) - h),?_⟩
  simp only [star,above,g,Int.cast_sum,Int.cast_sub,Int.cast_natCast]

lemma point_total (q : p.Valid) (u : p.a = (a:ℝ)) (P : CubeFamily α) (i : α) (h : ℕ) :
    p.D * (corrected p P a h i)^2 + #(P.filter (i ∈ ·))*p.base - p.bill ≤
      ∑ X ∈ P with i ∈ X, charge p P a h X i := by
  have b : bit P a i = 0 ∧ (#(P.filter (i ∈ ·)):ℝ) ≤ p.a ∨
      bit P a i = 1 ∧ p.a+1 ≤ (#(P.filter (i ∈ ·)):ℝ) := by
    rw [u]
    unfold bit
    split
    next w => exact Or.inr ⟨rfl,by exact_mod_cast w⟩
    next w => exact Or.inl ⟨rfl,by exact_mod_cast le_of_not_gt w⟩
  have e := DegreePlan.point q b (star_integer P a h i)
  simp only [charge,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,corrected,star] at e ⊢
  linarith only [e]

lemma extra_sum (p : DegreePlan) (P : CubeFamily α) (a : ℕ) (X : Finset α) :
    ∑ i ∈ X, p.extra (bit P a i) =
      #X*p.extra 0 + (∑ i ∈ X, bit P a i)*(p.extra 1-p.extra 0) := by
  have u : ∀ i ∈ X, p.extra (bit P a i) =
      p.extra 0 + bit P a i*(p.extra 1-p.extra 0) := by
    intro i _
    rcases bit_cases P a i with t|t <;> rw [t] <;> ring
  rw [sum_congr rfl u,sum_add_distrib,sum_const,nsmul_eq_mul,sum_mul]

lemma edge_total (q : p.Valid) (g : p.r = (r:ℝ)) (e : p.h = (h:ℝ))
    (P : CubeFamily α) (a : ℕ) (u : #X = r+1) :
    ∑ i ∈ X, charge p P a h X i ≤ cross (corrected p P a h) X + p.price := by
  obtain ⟨m,eq⟩ := bit_count P a X
  have y : 0 ≤ above P a h X*(above P a h X-1) := by
    rw [above,eq]
    exact integer_gap m h
  have v := DegreePlan.edge q _ (∑ i ∈ X, corrected p P a h i) y
  rw [show p.h+above P a h X = ∑ i ∈ X, bit P a i by rw [above,e];ring,g] at v
  simp only [charge,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    extra_sum,u,Nat.cast_add,Nat.cast_one,cross,squares]
  linarith only [v]



lemma rounded_total (s : P ⊆ V.powerset) (f : Uniform P r)
    (q : p.Valid) (g : p.r = (r:ℝ)) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) :
    p.D * squares (corrected p P a h) V + #P*p.profit ≤
      #V*p.bill + ∑ X ∈ P, cross (corrected p P a h) X := by
  have b := sum_le_sum (s:=V) fun i _ => point_total q u P i h
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,degree_total s f,
    sum_const,nsmul_eq_mul,incidence s (charge p P a h)] at b
  have c := sum_le_sum (s:=P) fun X z => edge_total q g e P a (f X z)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at c
  rw [DegreePlan.profit,g,squares]
  linarith only [b,c]

theorem rounded_complete (v : V.Nonempty) (s : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 3 ≤ r) (q : p.Valid)
    (g : p.r = (r:ℝ)) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) (d : p.D = den r)
    (m : #V*p.bill ≤ #P*p.profit) : FC V P := by
  have t : ∀ i, p.x-1/18 ≤ corrected p P a h i ∧ corrected p P a h i ≤ p.x+1+1/18 :=
    fun i => DegreePlan.test_bounds q (bit_cases P a i) _
  obtain ⟨i,hi⟩ := v
  have y : 0 < corrected p P a h i := by linarith only [q.floor,(t i).1]
  refine rayleigh_uniform s l ⟨i,hi,y.ne'⟩ (by omega) f ?_ ?_
  · intro X _ _
    refine ⟨fun j _ => by linarith only [q.floor,(t j).1],?_⟩
    intro j _ k _
    linarith only [q.floor,(t j).2,(t k).1]
  rw [← d]
  linarith only [m,rounded_total s f q g u e]


end Frankl.DegreeBound
