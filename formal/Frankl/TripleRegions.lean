module

public import Frankl.TripleClosure
public import Frankl.TripleEvenLow
public import Frankl.TripleEvenHigh
public import Frankl.TripleSingleLow
public import Frankl.TripleSingleHigh
public import Frankl.TripleCapLow
public import Frankl.TripleCapHigh

/-!
# Excluding every possible strict loss
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d a b q : ℝ}

lemma no_even_loss (l : limit ≤ h) (u : h ≤ 2/3) (k : Shape h s t d)
    (g : Bonus h s t d) : ¬ EvenLoss h s t d (min h cap) := by
  intro r
  rcases le_total d (1/10) with m|m
  · exact small_even l u k m r
  obtain ⟨_,_,e,f,z⟩ := k.sides
  obtain ⟨_,p,w⟩ := g
  have v := (between f).2
  rcases le_total h cap with h₀|h₀
  · rw [min_eq_left h₀] at r
    exact zoneA e f ⟨w,k.improved⟩ p z l h₀ m k.upper v r
  rw [min_eq_right h₀] at r
  exact zoneB e f ⟨w,k.improved⟩ p z h₀ u m k.upper v r

lemma no_single_loss (l : limit ≤ h) (u : h ≤ 2/3) (k : Shape h s t d)
    (g : Bonus h s t d) (v : s < 2*d) : ¬ SingleLoss h s t d (min h cap) := by
  intro r
  have m : 1/10 ≤ d := le_of_not_gt fun y => (short_direction l u k y.le).2.not_ge v.le
  obtain ⟨_,_,e,f,z⟩ := k.sides
  obtain ⟨_,p,w⟩ := g
  have b₀ := (between f).2
  rcases le_total h cap with h₀|h₀
  · rw [min_eq_left h₀] at r
    exact zoneC e f ⟨w,k.improved⟩ p z l h₀ m k.upper b₀ r
  rw [min_eq_right h₀] at r
  exact zoneD e f ⟨w,k.improved⟩ p z h₀ u m k.upper b₀ r

lemma no_cap_loss (l : limit ≤ h) (u : h ≤ 2/3)
    (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (z : s = d+(a+b)/2) : ¬ CapLoss h s d (min h cap) := by
  intro r
  have y : d ≤ h := by linarith only [(between e).1]
  have v := (between f).2
  have m : 1/10 ≤ d := by
    have t := r.condition
    have a₀ := min_le_left h cap
    have b₀ := min_le_right h cap
    unfold cap limit at t
    unfold cap at a₀ b₀
    linarith only [a₀,b₀,t]
  rcases le_total h cap with h₀|h₀
  · rw [min_eq_left h₀] at r
    exact zoneE e f z l h₀ m y v r
  rw [min_eq_right h₀] at r
  exact zoneF e f z h₀ u m y v r


end Frankl.TripleFC
