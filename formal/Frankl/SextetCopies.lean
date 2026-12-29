module

public import Frankl.SextetLower

/-!
# Using the same lower row three times across a common direction
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {m : α → ℕ} {w : ℕ} {a b : ℝ}

structure LowerFive (V : Finset α) (A : CubeFamily α) : Prop where
  fit : A ⊆ V.powerset
  one : ∀ i ∈ V, #(withoutCol A i) ≤ 3
  two : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → #(withoutCol (withoutCol A i) j) ≤ 1

lemma LowerFive.first (p : LowerFive V A) (D : CubeFamily α) (i : α) :
    #A ≤ credit V A D i + #(withoutCol A i) := by
  have := card_le_card (coverAt_sub p.fit i)
  have := col_withoutCol A i
  unfold credit
  omega

lemma LowerFive.spend (p : LowerFive V A) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j)
    (u : mark i D = #D) :
    #A + #(withoutCol A i) ≤ credit V A D j + 4 ∧
    3*#(withoutCol A i) ≤ credit V A D j + 3 := by
  have t : col (withoutCol A i) j ⊆ withoutCol (coverAt V A j) i := by
    intro X x
    obtain ⟨b,c⟩ := mem_filter.mp x
    obtain ⟨s,d⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨coverAt_sub p.fit j (mem_filter.mpr ⟨s,c⟩),d⟩
  have y := card_le_card t
  have a := col_withoutCol (withoutCol A i) j
  have b := p.two i hi j hj ne
  have c := p.one j hj
  have d := card_le_card (coverAt_sub p.fit j)
  have e := col_withoutCol A j
  have f := twice_without (rising_cover V A j) hi
  have g : #(withoutCol (coverAt V A j) i) ≤ #(coverAt V A j \ D) := by
    apply card_le_card
    intro X x
    obtain ⟨s,r⟩ := mem_filter.mp x
    exact mem_sdiff.mpr ⟨s,fun z => r ((common_iff D i).mp u X z)⟩
  unfold credit
  omega

structure Invoice (V : Finset α) (D A : CubeFamily α) (w x : ℕ) (m : α → ℕ) : Prop where
  tall : LowerFive V A
  count : #A + x = 15
  fee : x ≤ w
  raw : ∀ i ∈ V, credit V A D i + x ≤ m i + #(withoutCol D i)
  up : ∀ i ∈ V, credit V A D i + w ≤ m i + 2*#(withoutCol D i)

variable {x : ℕ}

lemma Invoice.rest (p : Invoice V D A w x m) (hi : i ∈ V) :
    12 ≤ m i + #(withoutCol D i) := by
  have := p.tall.first D i
  have := p.tall.one i hi
  have := p.raw i hi
  have := p.count
  omega

lemma Invoice.shift (p : Invoice V D A w x m) (hi : i ∈ V)
    (u : mark i D = #D) (y : m i ≤ 13)
    (hj : j ∈ V) (e : i ≠ j) :
    13 ≤ m j + #(withoutCol D j) ∧ w+3 ≤ m j + #(withoutCol D j) ∧
      (m i = 12 → w+6 ≤ m j + #(withoutCol D j)) := by
  have z := omit_bound i D (k:=0) (by rw [u];simp)
  have := p.tall.first D i
  have := p.tall.spend hi hj e u
  have := p.raw j hj
  have := p.up i hi
  have := p.count
  have := p.fee
  omega

theorem Invoice.bill (p : Invoice V D A w x m) (v : CutFive V D)
    (l : 9 ≤ w) (f : w ≤ #D) : Bill V D w m := by
  refine ⟨v,l,f,fun _ h => p.rest h,?_,fun _ h u y _ a => p.shift h u y a⟩
  intro i hi
  have := p.up i hi
  omega

end Frankl.EndpointFC
