module

public import Frankl.OverlapGroups

/-!
# Exact multiplicities in the sharp examples
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

structure Counts (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (k : ℕ) : Prop where
  many : #(group e H Z middle) = 5*k + 6
  lefts : #(group e H Z wingL) = k+1
  rights : #(group e H Z wingR) = k+1

lemma Pattern.bias_split (r : Pattern e H Z) (t : Fin 4) :
    bias H (e t) = (#(group e H Z middle):ℤ)*bias middle t +
      (#(group e H Z wingL):ℤ)*bias wingL t +
      (#(group e H Z wingR):ℤ)*bias wingR t + bias cube t + bias core t := by
  exact (bias_sum e H t).symm.trans (r.split (fun B => bias B t))

theorem Extremal.count (r : Extremal e H k) (p : part e H Z = cube) : Counts e H Z k := by
  have h := r.pattern p
  have d := h.central
  have y := h.tips
  obtain ⟨_,m,t,v⟩ := r.attains
  have a := h.bias_split 2
  rw [v,show bias middle 2 = 1 by decide,show bias wingL 2 = 0 by decide,
    show bias wingR 2 = -6 by decide,show bias core 2 = 0 by decide,
    show bias cube 2 = 0 by decide] at a
  exact ⟨by omega,by omega,by omega⟩

lemma Pattern.marked (r : Pattern e H Z) (n : Counts e H Z k) (t : Fin 4) :
    bias H (e t) = -(k:ℤ) := by
  have l : ∀ t : Fin 4, bias cube t = 0 ∧
      5*bias middle t + bias wingL t + bias wingR t = -1 ∧
      6*bias middle t + bias wingL t + bias wingR t + bias core t = 0 := by decide +kernel
  obtain ⟨j,a,b⟩ := l t
  rw [r.bias_split,n.many,n.lefts,n.rights,j]
  push_cast
  linear_combination (k:ℤ)*a + b

lemma Pattern.rows (r : Pattern e H Z) (n : Counts e H Z k) : #H = 82 + 55*k := by
  have d := (size_sum e H).symm.trans (r.split (fun B => (#B:ℤ)))
  rw [n.many,n.lefts,n.rights,centre_rows.1,wing_rows.1,wing_rows.2.1,all_rows.1,core_rows.1] at d
  omega

theorem Pattern.extremal (r : Pattern e H Z) (n : Counts e H Z k) (c : Joined H) :
    Extremal e H k := ⟨c,r.base,fun t => (r.marked n t).le,r.rows n⟩

theorem equality_iff (c : Joined H) :
    Extremal e H k ↔ ∃ Z, Pattern e H Z ∧ Counts e H Z k := by
  refine ⟨fun r => ?_,?_⟩
  · obtain ⟨Z,p⟩ := r.full
    exact ⟨Z,r.pattern p,r.count p⟩
  rintro ⟨_,f,n⟩
  exact f.extremal n c


end Frankl.TwoTriples
