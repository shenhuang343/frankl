module

public import Frankl.QuintScore

/-!
# Large cuts, exposed pairs and the two smallest row counts
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {q : α → ℝ} {w : ℕ} {a b : ℝ}

lemma Tariff.byBound (t : Tariff V D A w q) {u : ℕ} (f : w ≤ u)
    (s : ((u:ℝ)+2)*(16-#D) ≤ score V q D) : Paid V D w q := by
  have n : (#D:ℝ) ≤ 16 := by exact_mod_cast t.high
  exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr f) _)
    (sub_nonneg.mpr n)) s

lemma Tariff.large (t : Tariff V D A w q) (h : 10 ≤ #D) : Paid V D w q := by
  apply t.byBound t.cap
  rcases h.eq_or_lt with a|a
  · have m := t.mid (by omega) (by omega) (by omega)
    rw [← a]
    push_cast
    linarith only [t.plain,m]
  have b : (#D:ℝ) ≤ 16 := by exact_mod_cast t.high
  push_cast
  linarith only [t.plain,t.last a,b]

lemma Tariff.ninePaid (t : Tariff V D A w q) (h : #D = 9) : Paid V D w q := by
  have m := t.mid (by omega) (by omega) (by omega)
  have c : (w:ℝ) ≤ 8 := by exact_mod_cast t.cap
  rw [Paid,h]
  push_cast
  by_cases b : 12 ≤ total V D
  · linarith only [b,t.plain,c]
  obtain ⟨i,hi,e⟩ := t.nine h (by linarith only [b])
  have a := t.direct hi
  have s := t.six hi
  rw [e,h] at a
  rw [e] at s
  push_cast at a
  linarith only [s,m,a]

lemma Tariff.fourPaid (t : Tariff V D A w q) (h : #D = 4) : Paid V D w q := by
  apply t.byBound t.fee
  rw [h]
  push_cast
  rcases le_or_gt 10 (total V D) with s|s
  · have a := t.curve
    rw [h] at a
    push_cast at a
    linarith only [a,t.squares.1,s]
  obtain ⟨i,hi,j,hj,u,e,f⟩ := t.pair h s
  have a := t.two hi hj u
  rw [e,f,h] at a
  push_cast at a
  linarith only [a,t.pairPrice hi hj u e f]

lemma Tariff.more (t : Tariff V D A w q) (h : #D = 5) (s : 12 ≤ total V D) :
    Paid V D w q := by
  apply t.byBound t.fee
  have a := t.curve
  rw [h] at a ⊢
  push_cast at a ⊢
  linarith only [a,t.squares.2,s]

lemma Tariff.fivePaid (t : Tariff V D A w q) (h : #D = 5) : Paid V D w q := by
  rcases le_or_gt 12 (total V D) with s|s
  · exact t.more h s
  obtain ⟨i,hi,e⟩ := t.peak (by omega) s
  have m := t.mid (by omega) (by omega) (by omega)
  have b := t.fifth h hi e
  apply t.byBound t.fee
  rw [h]
  push_cast
  rcases lt_or_ge (credit V A D i) #A with x|x
  · have a := t.off hi (fun _ hj f => t.tall.other hj f (t.tall.miss hi x) e)
    rw [e,h] at a
    push_cast at a
    linarith only [a,b,m]
  have a := t.spot (a:=8-(#D:ℝ)/2) (b:=1/2) hi
    (fun j hj _ _ => by linarith only [t.base j hj])
  have y := t.full hi x
  rw [e,h] at a y
  push_cast at a y
  linarith only [a,y,b,m]

end Frankl.EndpointFC
