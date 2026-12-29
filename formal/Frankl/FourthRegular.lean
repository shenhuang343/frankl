module

public import Frankl.FourthDirection

/-!
# Three estimates according to the mass in the remaining directions
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

structure Regular (V : Finset α) (f : α → ℝ) (h m : ℝ) : Prop where
  series : Series V f 4 (h-m-1/4)
  cap : ∀ i ∈ V, f i ≤ 1/2-h+m
  r : 0 ≤ h-m-1/4
  z : 0 ≤ 1/2-h+m

omit [DecidableEq α] in
lemma Regular.two (r : Regular V f h m) :
    Bounded V f 2 (2*min (1/2-h+m) ((h-m-1/4)/3)) := by
  have a := r.series.both (k:=2) (by decide) (by decide) r.cap
  norm_num at a
  exact a

omit [DecidableEq α] in
lemma Regular.three (r : Regular V f h m) :
    Bounded V f 3 (3*min (1/2-h+m) ((h-m-1/4)/7)) := by
  have a := r.series.both (k:=3) (by decide) (by decide) r.cap
  norm_num at a
  exact a

omit [DecidableEq α] in
lemma Regular.four (r : Regular V f h m) :
    Bounded V f 4 (4*min (1/2-h+m) ((h-m-1/4)/15)) := by
  have a := r.series.both (k:=4) (by decide) (by decide) r.cap
  norm_num at a
  exact a



lemma Regular.first (r : Regular V f h m) (p : Peak V j g d e s)
    (l : 1*e ≤ s-d) (u : s-d ≤ 2*e) :
    ∃ a b, First h d e s m (f j) a b (dot V g f) := by
  let z := (1:ℝ)/2-h+m
  let R := h-m-1/4
  let a := min z (R/3)
  have az : a ≤ z := min_le_left ..
  have ar : a ≤ R/3 := min_le_right ..
  have a0 : 0 ≤ a := le_min r.z (div_nonneg r.r (by norm_num))
  let b := min z (R/7)
  have bz : b ≤ z := min_le_left ..
  have br : b ≤ R/7 := min_le_right ..
  have b0 : 0 ≤ b := le_min r.z (div_nonneg r.r (by norm_num))
  have ab : b ≤ a := le_min bz (br.trans (by have : 0 ≤ R := r.r; linarith))
  have w := p.adjust_weight.adjacent (k:=2) (by have := p.size; omega)
    (by norm_num; linarith only [l]) (by norm_num; linarith only [u]) r.two r.three
  norm_num at w
  refine ⟨a,b,sub_nonneg.mpr (by linarith only [l]),sub_nonneg.mpr u,a0,
    sub_nonneg.mpr az,?_,b0,sub_nonneg.mpr bz,?_,sub_nonneg.mpr ab,?_⟩
  · change 0 ≤ R-3*a
    linarith only [ar]
  · change 0 ≤ R-7*b
    linarith only [br]
  rw [p.adjust_dot]
  unfold dot
  dsimp [a,b,z,R]
  linarith only [w]

lemma Regular.next (r : Regular V f h m) (p : Peak V j g d e s)
    (l : 2*e ≤ s-d) (u : s-d ≤ 3*e) :
    ∃ a b, Next h d e s m (f j) a b (dot V g f) := by
  let z := (1:ℝ)/2-h+m
  let R := h-m-1/4
  let a := min z (R/7)
  have az : a ≤ z := min_le_left ..
  have ar : a ≤ R/7 := min_le_right ..
  have a0 : 0 ≤ a := le_min r.z (div_nonneg r.r (by norm_num))
  let b := min z (R/15)
  have bz : b ≤ z := min_le_left ..
  have br : b ≤ R/15 := min_le_right ..
  have b0 : 0 ≤ b := le_min r.z (div_nonneg r.r (by norm_num))
  have ab : b ≤ a := le_min bz (br.trans (by have : 0 ≤ R := r.r; linarith))
  have w := p.adjust_weight.adjacent (k:=3) (by have := p.size; omega)
    (by norm_num; linarith only [l]) (by norm_num; linarith only [u]) r.three r.four
  norm_num at w
  refine ⟨a,b,sub_nonneg.mpr (by linarith only [l]),sub_nonneg.mpr u,a0,
    sub_nonneg.mpr az,?_,b0,sub_nonneg.mpr bz,?_,sub_nonneg.mpr ab,?_⟩
  · change 0 ≤ R-7*a
    linarith only [ar]
  · change 0 ≤ R-15*b
    linarith only [br]
  rw [p.adjust_dot]
  unfold dot
  dsimp [a,b,z,R]
  linarith only [w]

lemma Regular.last (r : Regular V f h m) (p : Peak V j g d e s)
    (l : 3*e ≤ s-d) :
    ∃ a, Last h d e s m (f j) a (dot V g f) := by
  let z := (1:ℝ)/2-h+m
  let R := h-m-1/4
  let a := min z (R/15)
  have az : a ≤ z := min_le_left ..
  have ar : a ≤ R/15 := min_le_right ..
  have a0 : 0 ≤ a := le_min r.z (div_nonneg r.r (by norm_num))
  have c : Bounded V f 4 ((4:ℕ)*a) := by norm_num; exact r.four
  have w := p.adjust_weight.many (k:=4) (by have := p.size; omega)
    (by decide) (by norm_num; linarith only [l]) c
  refine ⟨a,sub_nonneg.mpr l,a0,sub_nonneg.mpr az,?_,?_⟩
  · change 0 ≤ R-15*a
    linarith only [ar]
  rw [p.adjust_dot]
  unfold dot
  linarith only [w]


end Frankl.QuarterFC
