module

public import Frankl.CentralTable

/-!
# Positive integral populations, block sizes and incidence counts
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {q : Index}

lemma Good.parameters (a : Good q) :
    ∃ b u : ℕ, q.h = 2*b+3 ∧ q.u = u+1 := by
  obtain ⟨b,u,h,p⟩ := a.integral
  cases b with
  | zero => norm_num at h; linarith only [a.size,h]
  | succ b =>
    cases u with
    | zero => norm_num at p;linarith only [a.pos,p]
    | succ u =>
      refine ⟨b,u,?_,?_⟩ <;> push_cast at h p <;> linarith only [h,p]

def Whole (x : ℝ) : Prop := 0 < x ∧ ∃ n : ℕ, x = n

lemma Whole.cast {x : ℝ} (i : Whole x) : (⌊x⌋₊:ℝ) = x := by
  obtain ⟨n,rfl⟩ := i.2
  simp

lemma Whole.pos {x : ℝ} (i : Whole x) : 0 < ⌊x⌋₊ := by
  have h : (0:ℝ) < ⌊x⌋₊ := i.cast.trans_gt i.1
  exact_mod_cast h

lemma Good.as_index (a : Good q) : ∃ b u : ℕ, q = Index.mk (2*b+3) (u+1) := by
  obtain ⟨b,u,h,v⟩ := a.parameters
  exact ⟨b,u,by rw [← h,← v]⟩

set_option maxHeartbeats 3500000 in
lemma Good.nodes_whole (a : Good q) (i : Cell) : Whole (q.nodes i) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  obtain ⟨s,z⟩ := i
  cases s <;> cases z
  all_goals
    dsimp [Whole,Index.nodes,block,Index.plus,Index.minus,Index.F,Index.k,Index.D,Index.A]
    ring_nf
    constructor
    · positivity
    norm_cast
    exact ⟨_,rfl⟩

set_option maxHeartbeats 3500000 in
lemma Good.edges_whole (a : Good q) (i : Cell) : Whole (q.edges i) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  obtain ⟨s,z⟩ := i
  cases s <;> cases z
  all_goals
    dsimp [Whole,Index.edges,block,Index.plus,Index.minus,Index.F,Index.k,Index.D,Index.A]
    ring_nf
    constructor
    · positivity
    norm_cast
    exact ⟨_,rfl⟩

set_option maxHeartbeats 15000000 in
lemma Good.table_whole (a : Good q) (i : Cell) (c : Cell) : Whole (q.table i c) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  obtain ⟨s,z⟩ := i
  obtain ⟨j,o⟩ := c
  cases j <;> cases o <;> cases s <;> cases z
  all_goals
    dsimp [Whole,Index.table,block,Index.deg,Index.nodes,Index.edges,Index.corner,Index.t,Index.w,
      Index.plus,Index.minus,Index.a,Index.l,Index.F,Index.k,Index.D,Index.A,digit]
    ring_nf
    constructor
    · positivity
    norm_cast
    exact ⟨_,rfl⟩

set_option maxHeartbeats 3500000 in
lemma Good.degree_whole (a : Good q) (i : Cell) : Whole (q.deg i) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  obtain ⟨s,z⟩ := i
  cases s <;> cases z
  all_goals
    dsimp [Whole,Index.deg,Index.a,Index.l,Index.A,Index.k,digit]
    ring_nf
    constructor
    · positivity
    norm_cast
    exact ⟨_,rfl⟩

set_option maxHeartbeats 3500000 in
lemma Good.first_whole (a : Good q) (i : Cell) : Whole (q.t i) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  obtain ⟨s,z⟩ := i
  cases s <;> cases z
  all_goals
    dsimp [Whole,Index.t,Index.a,Index.l,Index.A,Index.k,digit]
    ring_nf
    constructor
    · positivity
    norm_cast
    exact ⟨_,rfl⟩

set_option maxHeartbeats 3500000 in
lemma Good.second_whole (a : Good q) (i : Cell) : Whole (q.w i) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  obtain ⟨s,z⟩ := i
  cases s <;> cases z
  all_goals
    dsimp [Whole,Index.w,Index.a,Index.l,Index.A,Index.k,digit]
    ring_nf
    constructor
    · positivity
    norm_cast
    exact ⟨_,rfl⟩

lemma Good.ks (a : Good q) : Whole q.k := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  dsimp only [Whole,Index.k]
  exact ⟨by positivity,⟨2*(2*b+3)+1,by push_cast;rfl⟩⟩

lemma Good.sizes (a : Good q) (s : Bool) : Whole (q.h+digit s) := by
  obtain ⟨b,u,rfl⟩ := a.as_index
  cases s <;> dsimp [Whole,digit] <;> ring_nf <;>
    constructor <;> first | positivity | norm_cast;exact ⟨_,rfl⟩

theorem seven_divisibility {n m : ℕ}
    (h : (n:ℝ)*cutValue 7 (den 6) = m*(7:ℝ)) : 9068 ∣ n ∧ 13575 ∣ m := by
  norm_num [cutValue,den] at h
  have y : 13575*n=9068*m := by
    have p : 13575*(n:ℝ)=9068*(m:ℝ) := by linarith only [h]
    exact_mod_cast p
  have a : Nat.Coprime 9068 13575 := by decide
  exact ⟨a.dvd_of_dvd_mul_left ⟨m,y⟩,a.symm.dvd_of_dvd_mul_left ⟨n,y.symm⟩⟩

end Frankl.FourLevels
