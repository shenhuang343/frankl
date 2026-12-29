module

public import Frankl.SmallLower

/-!
# The price inequalities on a four-dimensional cut
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Tariff (V : Finset α) (D A : CubeFamily α) (w : ℕ) (q : α → ℝ) : Prop
    extends Four V D where
  tall : Tall V A
  few : #A ≤ 3
  cap : w ≤ 8
  fee : w ≤ #D
  enough : 7 ≤ #A + w
  floor : ∀ i ∈ V, 6 ≤ q i
  either : ∀ i ∈ V, q i = 10 ∨
    (9 - ((#D:ℝ)-mark i D)/2 + credit V A D i - #A ≤ q i ∧
      2 + (w:ℝ) - #D + mark i D + credit V A D i ≤ q i)

def Paid (V : Finset α) (D : CubeFamily α) (w : ℕ) (q : α → ℝ) :=
  ((w:ℝ)+2)*(16-#D) ≤ score V q D

variable {D : CubeFamily α} {q : α → ℝ} {w : ℕ} {a b : ℝ}

lemma Tariff.old (t : Tariff V D A w q) (hi : i ∈ V) (x : a ≤ 1)
    (c : (#A:ℝ) + a ≤ credit V A D i) :
    9 - ((#D:ℝ)-mark i D)/2 + a ≤ q i := by
  rcases t.either i hi with e|⟨e,_⟩
  · linarith only [e,x,mark_le_size i D]
  linarith only [e,c]

lemma Tariff.base (t : Tariff V D A w q) (i : α) (hi : i ∈ V) :
    8 - ((#D:ℝ)-mark i D)/2 ≤ q i := by
  have u : (#A:ℝ) ≤ credit V A D i + 1 := by exact_mod_cast t.tall.base D hi
  have a := t.old (a:=-1) hi (by norm_num) (by linarith only [u])
  linarith only [a]

lemma Tariff.full (t : Tariff V D A w q) (hi : i ∈ V) (x : #A ≤ credit V A D i) :
    9 - ((#D:ℝ)-mark i D)/2 ≤ q i := by
  have u : (#A:ℝ) ≤ credit V A D i := by exact_mod_cast x
  simpa using t.old (a:=0) hi (by norm_num) (by simpa using u)

lemma Tariff.plus (t : Tariff V D A w q) (hi : i ∈ V)
    (x : #A + 1 ≤ credit V A D i) :
    10 - ((#D:ℝ)-mark i D)/2 ≤ q i := by
  have h := t.old (a:=1) hi le_rfl (by exact_mod_cast x)
  linarith only [h]

lemma Tariff.new (t : Tariff V D A w q) (hi : i ∈ V) (x : a ≤ 10)
    (y : a ≤ 2 + (w:ℝ) - #D + mark i D + credit V A D i) :
    a ≤ q i := (t.either i hi).elim (fun e => e.symm ▸ x) (fun e => y.trans e.2)

lemma Tariff.direct (t : Tariff V D A w q) (hi : i ∈ V) :
    2 + (w:ℝ) - #D + mark i D ≤ q i := by
  apply t.new hi
  · have u : (w:ℝ) ≤ 8 := by exact_mod_cast t.cap
    linarith only [u,mark_le_size i D]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma Tariff.peakPrice (t : Tariff V D A w q) (hi : i ∈ V) (e : mark i D = #D) :
    8 ≤ q i ∧ 2 + (w:ℝ) ≤ q i := by
  constructor
  · linarith only [t.base i hi,e]
  linarith only [t.direct hi,e]

lemma Tariff.pairPrice (t : Tariff V D A w q) (hi : i ∈ V) (hj : j ∈ V)
    (u : i ≠ j) (e : mark i D = #D) (f : mark j D = #D) :
    18 ≤ q i + q j := by
  rcases lt_or_ge (credit V A D i) #A with a|a
  · have b := t.plus hj (t.tall.exchange hi hj u e f a)
    linarith only [b,f,t.base i hi,e]
  rcases lt_or_ge (credit V A D j) #A with b|b
  · have c := t.plus hi (t.tall.exchange hj hi u.symm f e b)
    linarith only [c,f,t.base j hj,e]
  linarith only [t.full hi a,t.full hj b,e,f]

end Frankl.EndpointFC
