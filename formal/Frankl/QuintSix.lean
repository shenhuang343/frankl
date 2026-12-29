module

public import Frankl.QuintSides

/-!
# Six rows and the cost of a missing coatom
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {q : α → ℝ} {w : ℕ} {a b : ℝ}

lemma Tariff.sixElse (t : Tariff V D A w q) (h : #D = 6) (hi : i ∈ V)
    (b : credit V A D i ≤ 1) (hj : j ∈ V) (e : i ≠ j) (u : 0 < mark j D) :
    7 ≤ q j := by
  have z : #A ≤ credit V A D j := by
    by_contra! y
    have a := t.tall.bonus hj hi e.symm (t.tall.miss hj y)
    unfold credit at b
    omega
  have a := t.full hj z
  rw [h] at a
  push_cast at a
  rcases gap D j 0 (by omega) with r|r <;> norm_num at r <;> linarith only [r,u,a]

lemma Tariff.sixExtra (t : Tariff V D A w q) (h : #D = 6) (hi : i ∈ V)
    (v : mark i D = #D) (y : credit V A D i = 0) (hj : j ∈ V)
    (e : i ≠ j) (u : 0 < mark j D) : 9 ≤ q j := by
  have m : #A = 1 := by
    have := t.enough
    have := t.fee
    have := t.tall.base D hi
    omega
  have z := t.tall.triple hi hj e (t.tall.miss (D:=D) hi (by omega)) v
  have z' : (3:ℝ) ≤ credit V A D j := by exact_mod_cast z
  have x := t.either j hj
  rcases x with a|⟨a,_⟩
  · linarith only [a]
  rw [h,m] at a
  push_cast at a
  rcases gap D j 0 (by omega) with r|r <;> norm_num at r <;> linarith only [r,u,a,z']

theorem Tariff.sixPaid (t : Tariff V D A w q) (h : #D = 6) : Paid V D w q := by
  have m := t.mid (by omega) (by omega) (by omega)
  rcases le_or_gt 12 (total V D) with s|s
  · apply t.byBound t.fee
    have a := t.curve
    rw [h] at a ⊢
    push_cast at a ⊢
    linarith only [a,t.even (by omega),s]
  obtain ⟨i,hi,e⟩ := t.peak (by omega) s
  have a := t.six hi
  have f := (t.peakPrice hi e).1
  rw [e,h] at a
  push_cast at a
  rcases (show w ≤ 6 by have := t.fee;omega).lt_or_eq with g|g
  · apply t.byBound (show w ≤ 5 by omega)
    rw [h]
    push_cast
    linarith only [a,f,m]
  rw [Paid,h,g]
  push_cast
  by_cases y : 2 ≤ credit V A D i
  · have b : (2:ℝ) ≤ credit V A D i := by exact_mod_cast y
    have r := t.new hi (a:=10) le_rfl (by rw [e,h,g];push_cast;linarith only [b])
    linarith only [a,r,m]
  by_cases x : credit V A D i = 0
  · have r := t.fixed (a:=9) hi (fun _ hj v u => t.sixExtra h hi e x hj v u)
    rw [e,h] at r
    push_cast at r
    linarith only [r,f,m]
  have r := t.fixed (a:=7) hi (fun _ hj v u => t.sixElse h hi (by omega) hj v u)
  have b : credit V A D i = 1 := by omega
  have z := t.new hi (a:=9) (by norm_num) (by rw [e,h,g,b];norm_num)
  rw [e,h] at r
  push_cast at r
  linarith only [r,z,m]

end Frankl.EndpointFC
