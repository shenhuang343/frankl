module

public import Frankl.FourSums

/-!
# Exact choice of the four weights at a central residue
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

structure Index where
  h : ℝ
  u : ℝ

variable (q : Index)

noncomputable def Index.k := 2*q.h+1
noncomputable def Index.a := q.k*q.u+q.h
noncomputable def Index.A := q.h*(2*q.u+1)
noncomputable def Index.F := (q.k+1)*q.A
noncomputable def Index.D := q.k*q.A
noncomputable def Index.l := (q.A-1)/2
noncomputable def Index.m := q.l+q.u+1
noncomputable def Index.x := (q.F+1)*(q.a+q.l/q.h)
noncomputable def Index.J := 4*q.k*q.A^2-1
noncomputable def Index.plan : Plan :=
  ⟨q.k,q.a,q.h,q.D,q.x,q.x+q.F,q.l,q.m,q.h,q.h⟩

lemma Index.shift : q.plan.change = 2*q.F := by
  dsimp only [Index.plan,Plan.change,Plan.G,Plan.T,Plan.L];ring

lemma Index.U₀ (h : 0 < q.h) : q.plan.U 0 = q.F+1 := by
  rw [Plan.U,q.shift]
  dsimp only [Index.plan,Plan.G,Plan.T,Plan.L,Plan.value,Plan.t,Index.x]
  field_simp
  unfold Index.l Index.F Index.a Index.D Index.k Index.A
  ring

lemma Index.U₁ (h : 0 < q.h) : q.plan.U 1 = q.F-1 := by
  rw [Plan.U,q.shift]
  dsimp only [Index.plan,Plan.G,Plan.T,Plan.L,Plan.value,Plan.t,Index.x]
  field_simp
  unfold Index.m Index.l Index.F Index.a Index.D Index.k Index.A
  ring

set_option maxHeartbeats 2000000 in
lemma Index.low (h : 0 < q.h) :
    q.plan.unitPay+q.x^2-(q.plan.G 0-2*q.x-1)=(q.F-1)^2*(q.F+1) := by
  unfold Plan.unitPay Plan.W Plan.C
  rw [q.U₀ h,q.U₁ h]
  dsimp only [Plan.A,Plan.G,Plan.T,Plan.L,Plan.value,Plan.t,Index.plan,Index.x]
  field_simp
  unfold Index.m Index.l Index.F Index.a Index.D Index.k Index.A
  ring

set_option maxHeartbeats 2000000 in
lemma Index.high (h : 0 < q.h) :
    q.plan.W-q.plan.unitPay-(q.x+q.F)^2=q.F^2*(q.F-1) := by
  unfold Plan.unitPay Plan.W Plan.C
  rw [q.U₀ h,q.U₁ h]
  dsimp only [Plan.A,Plan.G,Plan.T,Plan.L,Plan.value,Plan.t,Index.plan,Index.x]
  field_simp
  unfold Index.m Index.l Index.F Index.a Index.D Index.k Index.A
  ring

set_option maxHeartbeats 2600000 in
lemma Index.total_rate (h : 0 < q.h) :
    2*q.h*q.plan.rate=(q.h+1)^2*(q.F^2-1)*q.J := by
  unfold Plan.rate Plan.unitPay Plan.W Plan.C
  rw [q.U₀ h,q.U₁ h]
  dsimp only [Plan.A,Plan.T,Plan.L,Plan.value,Plan.t,Index.plan,Index.x]
  field_simp
  unfold Index.m Index.l Index.F Index.a Index.D Index.J Index.k Index.A
  ring

set_option maxHeartbeats 2600000 in
lemma Index.total_bill (h : 0 < q.h) :
    4*q.h*q.plan.bill=(q.h+1)*(q.F^2-1)*
      ((q.h+1)*(2*q.u+1)*q.J-2*q.h*q.A) := by
  unfold Plan.bill Plan.unitPay Plan.W Plan.C
  rw [q.U₀ h,q.U₁ h]
  dsimp only [Plan.A,Plan.T,Plan.L,Plan.value,Plan.t,Index.plan,Index.x]
  field_simp
  unfold Index.m Index.l Index.F Index.a Index.D Index.J Index.k Index.A
  ring

end Frankl.FourLevels
