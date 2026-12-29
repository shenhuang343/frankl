module

public import Frankl.QuintSix

/-!
# Large directions on the central two levels
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {q : α → ℝ} {w : ℕ} {a b : ℝ}

lemma Tariff.heavy (_t : Tariff V D A w q) (h : #D ≤ 8)
    (n : ¬ ∃ i ∈ V, mark i D = #D) (i) (hi : i ∈ V) : mark i D ≤ 6 := by
  have u := mark_without D i
  have k : 0 < #(withoutCol D i) := by
    by_contra! y
    rw [show #(withoutCol D i)=0 by omega] at u
    push_cast at u
    exact n ⟨i,hi,by linarith only [u]⟩
  have v : (1:ℝ) ≤ #(withoutCol D i) := by exact_mod_cast k
  have a : (#D:ℝ) ≤ 8 := by exact_mod_cast h
  linarith only [a,u,v]

lemma Tariff.sevenPeak (t : Tariff V D A w q) (h : #D = 7)
    (hi : i ∈ V) (e : mark i D = #D) : Paid V D w q := by
  have m := t.mid (by omega) (by omega) (by omega)
  have a := t.six hi
  obtain ⟨_,c⟩ := t.peakPrice hi e
  rw [e,h] at a
  push_cast at a
  have d : (w:ℝ) ≤ 7 := by exact_mod_cast (show w ≤ 7 by have := t.fee;omega)
  rw [Paid,h]
  push_cast
  linarith only [a,m,c,d]

lemma Tariff.eightPeak (t : Tariff V D A w q) (h : #D = 8)
    (hi : i ∈ V) (e : mark i D = #D) : Paid V D w q := by
  have a : q i * mark i D ≤ score V q D :=
    single_le_sum (s:=V) (f:=fun j => q j * mark j D)
      (fun j hj => mul_nonneg (le_trans (by norm_num) (t.floor j hj)) (t.pos j hj)) hi
  rw [e,h] at a
  rw [Paid,h]
  push_cast at a ⊢
  linarith only [a,(t.peakPrice hi e).2]

lemma Tariff.strong (t : Tariff V D A w q) (u : #D = w)
    (d : ∀ i ∈ V, mark i D ≤ 6) (hi : i ∈ V) (x : 2 ≤ credit V A D i) :
    4 + 1*mark i D ≤ q i := by
  have v : (2:ℝ) ≤ credit V A D i := by exact_mod_cast x
  exact t.new hi (by linarith only [d i hi]) (by rw [u];linarith only [v])

lemma Tariff.three (t : Tariff V D A w q) (u : #D = w)
    (d : ∀ i ∈ V, mark i D ≤ 6) (z : 3 ≤ #A) :
    4*total V D + second V D ≤ score V q D := by
  have v := t.all (a:=4) (b:=1) (fun i hi _ => t.strong u d hi
    (by have := t.tall.base D hi;omega))
  simpa using v

end Frankl.EndpointFC
