module

public import Frankl.SecondScale

/-!
# The uniform system inequality including integral edge sums
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {p : DegreePlan} {F : ℝ}

noncomputable def candidate (p : DegreePlan) (F : ℝ) (P : CubeFamily α) (a h : ℕ) (i : α) :=
  p.x+bit P a i + state p P a h i/F

noncomputable def due (p : DegreePlan) (F : ℝ) (P : CubeFamily α) (a h : ℕ)
    (X : Finset α) (i : α) :=
  2*(p.mid+above P a h X)*candidate p F P a h i - (candidate p F P a h i)^2 -
    extra p F (bit P a i)*above P a h X + (1+fee p F)*bit P a i +
    (tilt (p.level 0)+jump p*above P a h X)*state p P a h i/F^2

lemma due_point (q : Possible p F) (u : p.a = (a:ℝ)) (P : CubeFamily α) (i : α) (h : ℕ) :
    p.D * (candidate p F P a h i)^2 + #(P.filter (i ∈ ·))*base p F - bill p F ≤
      ∑ X ∈ P with i ∈ X, due p F P a h X i := by
  have b : bit P a i = 0 ∧ (#(P.filter (i ∈ ·)):ℝ) ≤ p.a ∨
      bit P a i = 1 ∧ p.a+1 ≤ (#(P.filter (i ∈ ·)):ℝ) := by
    rw [u]
    unfold bit
    split
    next w => exact Or.inr ⟨rfl,by exact_mod_cast w⟩
    next w => exact Or.inl ⟨rfl,by exact_mod_cast le_of_not_gt w⟩
  have e := q.point b (star_integer P a h i)
  simp only [due,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,candidate,state,DegreeBound.star,div_eq_mul_inv] at e ⊢
  linarith only [e]

lemma extras (p : DegreePlan) (F : ℝ) (P : CubeFamily α) (a : ℕ) (X : Finset α) :
    ∑ i ∈ X, extra p F (bit P a i) =
      #X*extra p F 0 + (∑ i ∈ X, bit P a i)*(extra p F 1-extra p F 0) := by
  have u : ∀ i ∈ X, extra p F (bit P a i) =
      extra p F 0 + bit P a i*(extra p F 1-extra p F 0) := by
    intro i _
    rcases bit_cases P a i with t|t <;> rw [t] <;> ring
  rw [sum_congr rfl u,sum_add_distrib,sum_const,nsmul_eq_mul,sum_mul]

lemma candidate_sum (q : Possible p F) (g : p.r = (r:ℝ)) (e : p.h = (h:ℝ))
    (P : CubeFamily α) (a : ℕ) (u : #X = r+1) :
    (∑ i ∈ X, state p P a h i) =
       F*((∑ i ∈ X, candidate p F P a h i)-p.mid-above P a h X) := by
  have t : 0 < F := by linarith only [q.bound,q.range.large]
  simp only [candidate,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,
    above,DegreePlan.mid,e,g,u,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma due_edge (q : Possible p F) (g : p.r = (r:ℝ)) (w : p.a = (a:ℝ)) (e : p.h = (h:ℝ))
    (P : CubeFamily α) (u : #X = r+1) :
    ∑ i ∈ X, due p F P a h X i ≤ cross (candidate p F P a h) X + price p F := by
  obtain ⟨m,eq⟩ := bit_count P a X
  have y : 0 ≤ above P a h X*(above P a h X-1) := by
    rw [above,eq]
    exact integer_gap m h
  have v := q.edge _ _ _ y (edge_residue q.range g w e P u) (candidate_sum q g e P a u)
  rw [show p.h+above P a h X = ∑ i ∈ X, bit P a i by rw [above,e];ring,g] at v
  simp only [due,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← sum_div,
    extras,u,Nat.cast_add,Nat.cast_one,cross,squares]
  linarith only [v]



lemma total (s : P ⊆ V.powerset) (f : Uniform P r)
    (q : Possible p F) (g : p.r = (r:ℝ)) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) :
    p.D * squares (candidate p F P a h) V + #P*profit p F ≤
      #V*bill p F + ∑ X ∈ P, cross (candidate p F P a h) X := by
  have b := sum_le_sum (s:=V) fun i _ => due_point q u P i h
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,degree_total s f,
    sum_const,nsmul_eq_mul,incidence s (due p F P a h)] at b
  have c := sum_le_sum (s:=P) fun X z => due_edge q g u e P (f X z)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at c
  rw [profit,g,squares]
  linarith only [b,c]

lemma candidate_bounds (q : Possible p F) (P : CubeFamily α) (a h : ℕ) (i : α) :
    p.x-1/18 ≤ candidate p F P a h i ∧ candidate p F P a h i ≤ p.x+1+1/18 := by
  have e : 18 ≤ F := by linarith only [q.range.degree,q.size]
  have l : 0 < F := by linarith only [e]
  have b : |state p P a h i/F| ≤ 1/18 := by
    rw [abs_div,abs_of_pos l]
    exact div_le_div₀ (by norm_num) (stepAt_abs _ _) (by norm_num) e
  have u := abs_le.mp b
  unfold candidate
  rcases bit_cases P a i with t|t <;> rw [t] <;> constructor <;> linarith only [u.1,u.2]

theorem complete (v : V.Nonempty) (s : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 3 ≤ r) (q : Possible p F)
    (g : p.r = (r:ℝ)) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) (d : p.D = den r)
    (m : #V*bill p F ≤ #P*profit p F) : FC V P := by
  have t := candidate_bounds q P a h
  obtain ⟨i,hi⟩ := v
  have y : 0 < candidate p F P a h i := by linarith only [q.range.lower,(t i).1]
  refine rayleigh_uniform s l ⟨i,hi,y.ne'⟩ (by omega) f ?_ ?_
  · intro X _ _
    refine ⟨fun j _ => by linarith only [q.range.lower,(t j).1],?_⟩
    intro j _ k _
    linarith only [q.range.lower,(t j).2,(t k).1]
  rw [← d]
  linarith only [m,total s f q g u e]


end Frankl.TwoRounds
