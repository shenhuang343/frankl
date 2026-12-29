module

public import Frankl.FourRealization

/-!
# A constant sum at each point and at each edge forces the exact mean
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable (q : Index)

noncomputable def Index.b₀ := (q.F+1)*(q.F+q.h-1)
noncomputable def Index.b₁ := q.h*(2*(q.h+1)*(2*q.u+1)-1)
noncomputable def Index.b₂ := -q.k*q.b₁-2*q.h*(q.h+1)
noncomputable def Index.unit := (q.h+1)^2*q.J
noncomputable def Index.fixed := q.a*q.b₀+q.l*(q.b₁+1)

noncomputable def Index.charge (i c : Cell) :=
  q.b₀+q.b₂*digit i.1-q.k*digit i.2+(q.b₁+2*q.h*digit i.1)*digit c.1+digit c.2

lemma Index.point_charge (i : Cell) :
    q.deg i*(q.b₀+q.b₂*digit i.1-q.k*digit i.2)
      +(q.b₁+2*q.h*digit i.1)*q.t i+q.w i = q.fixed := by
  obtain ⟨s,z⟩ := i
  cases s <;> cases z <;>
    dsimp [Index.deg,Index.t,Index.w,Index.fixed,Index.b₀,Index.b₂,Index.b₁,Index.F,
      Index.a,Index.l,Index.k,Index.A,digit] <;> ring

lemma Index.edge_charge (c : Cell) :
    q.k*(q.b₀+q.b₁*digit c.1+digit c.2)+(q.b₂+2*q.h*digit c.1)*(q.h+digit c.1)-
      q.k*(q.h+digit c.2) = q.unit := by
  obtain ⟨j,o⟩ := c
  cases j <;> cases o <;>
    dsimp [Index.unit,Index.J,Index.b₀,Index.b₂,Index.b₁,Index.F,
      Index.k,Index.A,digit] <;> ring

lemma Index.scale :
    2*q.fixed = (q.h+1)*((q.h+1)*(2*q.u+1)*q.J-2*q.h*q.A) := by
  unfold Index.fixed Index.J Index.b₀ Index.b₁ Index.a Index.F Index.l Index.k Index.A
  ring

variable {q}

lemma Good.payment (a : Good q) : q.fixed=q.fraction*q.unit := by
  have h := a.hpos
  have j := a.jpos
  rw [Index.fraction,Index.unit]
  field_simp
  linarith only [q.scale]

variable (u : Realization q V P)

lemma Realization.point_sum (h : i ∈ V) :
    ∑ X ∈ P with i ∈ X, q.charge (u.mark i) (u.kind X) = q.fixed := by
  have e := (u.points i h).affine_sum (q.b₀+q.b₂*digit (u.mark i).1-q.k*digit (u.mark i).2)
    (q.b₁+2*q.h*digit (u.mark i).1) 1
  simp only [one_mul] at e
  exact e.trans (q.point_charge _)

lemma Realization.edge_sum (h : X ∈ P) :
    ∑ i ∈ X, q.charge (u.mark i) (u.kind X) = q.unit := by
  have e := (u.edges X h).affine_sum (q.b₀+q.b₁*digit (u.kind X).1+digit (u.kind X).2)
    (q.b₂+2*q.h*digit (u.kind X).1) (-q.k)
  rw [← q.edge_charge (u.kind X)]
  rw [neg_mul,← sub_eq_add_neg] at e
  refine Eq.trans (sum_congr (s₁:=X) rfl ?_) e
  intro i _
  unfold Index.charge
  ring

theorem Realization.average (u : Realization q V P) (a : Good q) :
    (#P:ℝ)*q.k=(#V:ℝ)*cutValue q.k q.D := by
  have h := incidence u.fit (fun X i => q.charge (u.mark i) (u.kind X))
  rw [sum_congr rfl (fun i e => u.point_sum e),sum_congr rfl (fun X e => u.edge_sum e),
    sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,a.payment,← mul_assoc] at h
  have x := a.hpos
  have y := a.jpos
  have z : 0 < q.unit := by rw [Index.unit];positivity
  have t := mul_right_cancel₀ z.ne' h
  rw [a.threshold,← t]
  ring

end Frankl.FourLevels
