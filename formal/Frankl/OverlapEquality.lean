module

public import Frankl.OverlapFrequency

/-!
# The only local choices at equality
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

structure Extremal (e : Fin 4 ↪ α) (H : CubeFamily α) (k : ℕ) : Prop where
  closed : Joined H
  base : part e H ∅ = core
  limit : Deficit e H k
  size : #H = 82 + 55*k

lemma at_minimum (c : Joined H) (s : Triples e H) (u : Deficit e H k)
    (k0 : 0 < k) (h : #H = 82 + 55*k) : Extremal e H k := by
  have x : ∅ ∈ H := by
    by_contra n
    have z := missing c s u n
    omega
  exact ⟨c,internal c (s.core_in c x) u k0,u,h⟩

lemma Extremal.attains (r : Extremal e H k) :
    amount e H cost = 82 ∧ amount e H centre = -(k:ℤ) ∧
    amount e H total = -2*(k:ℤ) ∧ ∀ t, bias H (e t) = -(k:ℤ) :=
  tight r.closed r.base r.limit r.size

lemma Extremal.full (r : Extremal e H k) : ∃ Z, part e H Z = cube := by
  obtain ⟨Z,_,_,p⟩ := forced_cube r.closed r.base r.limit
  exact ⟨Z,p⟩

def choices : Cells → Prop := fun B => B = middle ∨ B = wingL ∨ B = wingR

lemma Extremal.shape (r : Extremal e H k) (p : part e H Z = cube) (v : X ∈ others e H Z) :
    choices (part e H X) := by
  have y := r.attains.1
  rw [split_amount r.base p,all_rows.2.2.2,core_rows.2.2.2] at y
  have d (Y) := part_stable r.closed (exact_in r.base) Y
  have z := single_le_sum (f:=fun Y => cost (part e H Y))
    (fun Y _ => (cost_classification (d Y)).1) v
  have w := (cost_classification (d X)).1
  have t := (cost_zero (d X)).mp (by omega)
  exact t.resolve_left (active_part.mp (mem_others.mp v).2.2).ne_empty

lemma Extremal.unique (r : Extremal e H k) (p : part e H Z = cube) (v : part e H X = cube) :
    X = Z := by
  by_contra n
  have h := r.shape p (mem_others.mpr ⟨n,cube_nonempty r.base v,cube_active v⟩)
  rw [v] at h
  exact (show ¬ (cube=middle ∨ cube=wingL ∨ cube=wingR) by decide) h

lemma Extremal.has_empty (r : Extremal e H k) (h : X ∈ tags e H) : ∅ ∈ part e H X := by
  obtain ⟨Z,p⟩ := r.full
  by_cases x : X = ∅
  · rw [x,r.base]
    decide
  by_cases z : X = Z
  · rw [z,p]
    exact in_cube _
  rcases r.shape p (mem_others.mpr ⟨z,x,h⟩) with v|v|v <;> rw [v] <;> decide

lemma Extremal.top (r : Extremal e H k) (p : part e H Z = cube) (h : X ∈ tags e H) : X ⊆ Z := by
  have d : part e H (X ∪ Z) = cube := by
    refine Subset.antisymm (fun T _ => in_cube T) fun T t => ?_
    simpa only [empty_union] using part_join r.closed (r.has_empty h) (p.symm ▸ t)
  exact union_eq_right.mp (r.unique p d)


end Frankl.TwoTriples
