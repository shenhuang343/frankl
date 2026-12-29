module

public import Frankl.CentralArithmetic

/-!
# The two margins and the eigenvector on four point and four edge types
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

abbrev Cell := Bool × Bool

def block {β : Type*} (a b c d : β) : Cell → β
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

noncomputable def digit (b : Bool) : ℝ := if b then 1 else 0

lemma digit_bit (b : Bool) : digit b = 0 ∨ digit b = 1 := by
  cases b <;> simp [digit]

lemma four_sum {β : Type*} [AddCommMonoid β] (f : Cell → β) :
    ∑ i, f i = f (false,false)+f (false,true)+f (true,false)+f (true,true) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  ac_rfl

variable (q : Index)

noncomputable def Index.plus := 2*q.D+q.h+1
noncomputable def Index.minus := 2*q.D-q.h-1

noncomputable def Index.nodes : Cell → ℝ :=
  block ((q.F+q.h-1)*q.plus) ((q.h+1)*(2*q.A+1)*q.minus)
    ((q.F-q.h+1)*q.minus) ((q.h+1)*(2*q.A-1)*q.plus)

noncomputable def Index.edges : Cell → ℝ :=
  block ((q.h+1)*(q.h*(2*q.u+1)*(2*q.u+3)-q.u-1)*q.plus)
    ((q.h*(q.h+1)*(4*q.u^2-1)-q.h*(q.u+1)+q.u-1)*q.minus)
    ((q.h+1)*(q.h*(2*q.u-1)*(2*q.u+1)+q.u)*q.minus)
    ((q.h*(q.h+1)*(2*q.u+1)*(2*q.u+3)+q.h*q.u-q.u-2)*q.plus)

noncomputable def Index.deg (i : Cell) := q.a+digit i.1
noncomputable def Index.t (i : Cell) := q.l+(q.u+1)*digit i.1+digit i.2
noncomputable def Index.w (i : Cell) := q.l+digit i.1+(q.u+digit i.1)*digit i.2
noncomputable def Index.mass (i : Cell) := q.x+q.F*digit i.1+digit i.2
noncomputable def Index.base := q.k*q.x+q.h*q.F+q.h
noncomputable def Index.total (c : Cell) := q.base+q.F*digit c.1+digit c.2

noncomputable def Index.corner (i : Cell) :=
  ((q.h+1)/2-digit i.1*(1-digit i.2))*q.edges (false,true)

noncomputable def Index.table (i : Cell) : Cell → ℝ :=
  block ((q.deg i-q.t i)*q.nodes i-q.corner i) (q.corner i)
    ((q.t i-q.w i)*q.nodes i+q.corner i) (q.w i*q.nodes i-q.corner i)

lemma Index.node_sum : ∑ i, q.nodes i = 4*(q.h+1)*q.J := by
  rw [four_sum]
  dsimp only [Index.nodes,block,Index.J,Index.plus,Index.minus,Index.F,Index.D,Index.k]
  ring

lemma Index.edge_sum : ∑ c, q.edges c = 2*((q.h+1)*(2*q.u+1)*q.J-2*q.h*q.A) := by
  rw [four_sum]
  dsimp only [Index.edges,block,Index.J,Index.plus,Index.minus,Index.D,Index.k,Index.A]
  ring

lemma Index.row (i : Cell) :
    ∑ c, q.table i c = q.nodes i*q.deg i ∧
    q.table i (true,false)+q.table i (true,true) = q.nodes i*q.t i ∧
    q.table i (false,true)+q.table i (true,true) = q.nodes i*q.w i := by
  rw [four_sum]
  dsimp only [Index.table,block]
  exact ⟨by ring,by ring,by ring⟩

variable {q}

lemma Good.eigen (a : Good q) (i : Cell) :
    q.deg i*q.base+q.F*q.t i+q.w i=(q.D+q.deg i)*q.mass i := by
  have h := a.hpos
  obtain ⟨s,z⟩ := i
  cases s <;> cases z <;>
    dsimp [Index.deg,Index.t,Index.w,Index.base,Index.mass,digit,Index.x] <;>
    field_simp <;> unfold Index.l Index.a Index.F Index.D Index.k Index.A <;> ring

lemma Good.bounds (a : Good q) (i : Cell) :
    0 < q.t i ∧ q.t i < q.deg i ∧
    q.x ≤ q.mass i ∧ 3*q.mass i ≤ 4*q.x := by
  have y : 0 < q.h*q.u := mul_pos a.hpos (by linarith only [a.pos])
  obtain ⟨s,z⟩ := i
  cases s <;> cases z <;>
    dsimp [Index.t,Index.deg,Index.mass,Index.a,Index.l,Index.A,Index.k,digit] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a.size,a.pos,a.F,a.x,y]

lemma Good.mean (a : Good q) :
    (∑ c, q.edges c)*q.k=(∑ i, q.nodes i)*cutValue q.k q.D := by
  have h := a.hpos
  have j := a.jpos
  rw [a.threshold,q.edge_sum,q.node_sum,Index.fraction]
  field_simp
  ring

set_option maxHeartbeats 6500000 in
lemma Index.column (p : Index) (c : Cell) :
    ∑ i, p.table i c=p.edges c*p.k ∧
    p.table (true,false) c+p.table (true,true) c=p.edges c*(p.h+digit c.1) ∧
    p.table (false,true) c+p.table (true,true) c=p.edges c*(p.h+digit c.2) := by
  rw [four_sum]
  obtain ⟨j,o⟩ := c
  cases j <;> cases o <;>
    dsimp [Index.table,block,Index.deg,Index.nodes,Index.edges,Index.corner,Index.t,Index.w,
      Index.plus,Index.minus,Index.a,Index.l,Index.F,Index.k,Index.D,Index.A,digit] <;>
    exact ⟨by ring,by ring,by ring⟩

end Frankl.FourLevels
