module

public import Frankl.QuintPeak

/-!
# Boundary at least twelve on the two central levels
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {q : α → ℝ} {w : ℕ} {a b : ℝ}

theorem Tariff.sevenPaid (t : Tariff V D A w q) (h : #D = 7) : Paid V D w q := by
  by_cases y : ∃ i ∈ V, mark i D = #D
  · obtain ⟨i,hi,e⟩ := y
    exact t.sevenPeak h hi e
  have d := t.heavy (by omega) y
  have s : 12 ≤ total V D := le_of_not_gt fun x => y (t.peak (by omega) x)
  rcases (show w ≤ 7 by have := t.fee;omega).lt_or_eq with e|e
  · apply t.byBound (show w ≤ 6 by omega)
    have a := t.curve
    rw [h] at a ⊢
    push_cast at a ⊢
    linarith only [a,t.squares.2,s]
  rw [Paid,h,e]
  push_cast
  by_cases z : 3 ≤ #A
  · linarith only [t.three (h.trans e.symm) d z,t.squares.2,s]
  by_cases b : ∀ i ∈ V, #A ≤ credit V A D i
  · have u := t.steady b
    rw [h] at u
    push_cast at u
    linarith only [u,t.squares.2,s]
  push Not at b
  obtain ⟨i,hi,b⟩ := b
  have u := t.off hi fun _ hj ne => t.tall.one_bad (by omega) hi hj ne b
  rw [h] at u
  push_cast at u
  linarith only [u,t.seventh h hi,s]

lemma Tariff.eightOne (t : Tariff V D A w q) (h : #D = 8) (d : ∀ i ∈ V, mark i D ≤ 6)
    (s : 12 ≤ total V D) (z : #A ≤ 1) (hi : i ∈ V) (b : credit V A D i < #A) :
    80 ≤ score V q D := by
  have u := t.spot (a:=6) (b:=1/2) hi (fun j hj ne _ => by
    have k := t.tall.bonus hi hj ne (t.tall.miss hi b)
    have x : #A + 1 ≤ credit V A D j := by unfold credit;omega
    have f := t.plus hj x
    rw [h] at f
    push_cast at f
    linarith only [f])
  have x := t.base i hi
  rw [h] at x
  push_cast at x
  have k := mul_le_mul_of_nonneg_right x (t.pos i hi)
  linarith only [u,s,d i hi,k,t.even (by omega)]

lemma Tariff.eightTwo (t : Tariff V D A w q) (h : #D = 8) (d : ∀ i ∈ V, mark i D ≤ 6)
    (s : 12 ≤ total V D) (z : #A = 2) (e : #D = w) (hi : i ∈ V)
    (b : credit V A D i < #A) : 80 ≤ score V q D := by
  have u := t.spot (a:=4) (b:=1) hi (fun _ hj ne _ => t.strong e d hj
    (z.ge.trans (t.tall.one_bad z.le hi hj ne b)))
  have x : (1:ℝ) ≤ credit V A D i := by
    exact_mod_cast (show 1 ≤ credit V A D i by have := t.tall.base D hi;omega)
  have f := t.new hi (a:=3+mark i D) (by linarith only [d i hi]) (by rw [e];linarith only [x])
  have k := mul_le_mul_of_nonneg_right f (t.pos i hi)
  linarith only [u,s,d i hi,k,t.even (by omega)]

theorem Tariff.eightPaid (t : Tariff V D A w q) (h : #D = 8) : Paid V D w q := by
  by_cases y : ∃ i ∈ V, mark i D = #D
  · obtain ⟨i,hi,e⟩ := y
    exact t.eightPeak h hi e
  have d := t.heavy h.le y
  have s : 12 ≤ total V D := le_of_not_gt fun x => y (t.peak h.le x)
  rcases t.cap.lt_or_eq with e|e
  · apply t.byBound (show w ≤ 7 by omega)
    rw [h]
    push_cast
    linarith only [t.plain,s]
  rw [Paid,h,e]
  norm_num
  by_cases z : 3 ≤ #A
  · linarith only [t.three (h.trans e.symm) d z,t.squares.2,s]
  by_cases b : ∀ i ∈ V, #A ≤ credit V A D i
  · have u := t.steady b
    rw [h] at u
    push_cast at u
    linarith only [u,t.even (by omega),s]
  push Not at b
  obtain ⟨i,hi,b⟩ := b
  rcases (show #A ≤ 1 ∨ #A = 2 by omega) with f|f
  · exact t.eightOne h d s f hi b
  exact t.eightTwo h d s f (h.trans e.symm) hi b

theorem Tariff.paid (t : Tariff V D A w q) : Paid V D w q := by
  have u := t.low
  rcases (show #D=4 ∨ #D=5 ∨ #D=6 ∨ #D=7 ∨ #D=8 ∨ #D=9 ∨ 10≤#D by omega)
      with h|h|h|h|h|h|h
  · exact t.fourPaid h
  · exact t.fivePaid h
  · exact t.sixPaid h
  · exact t.sevenPaid h
  · exact t.eightPaid h
  · exact t.ninePaid h
  exact t.large h

end Frankl.EndpointFC
