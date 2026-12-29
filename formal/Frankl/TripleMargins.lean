module

public import Frankl.SectionEquality

/-!
# Three branches of the weighted comparison after deleting up to three columns
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d y q : ℝ}

noncomputable def limit : ℝ := 39/148
noncomputable def cap : ℝ := 67/148
noncomputable def offset : ℝ := 10/148

noncomputable def baseline (h s q : ℝ) := (offset+limit)*s - (offset+q)*(1-h)

noncomputable def special (h s d q : ℝ) :=
  baseline h s q + (q-limit-2*(h-d)/3)*d

noncomputable def margin (h s t q : ℝ) :=
  (offset+3*limit/2-h/2)*s + t/2 - (offset+q)*(1-h)

noncomputable def gap (h q : ℝ) := q-(h+2*limit)/3
noncomputable def tilt (h d q : ℝ) := q-3*limit/2-(h-d)/6

structure Moments (h s t d y : ℝ) : Prop where
  derivative : 4*h*(1-h)+y/4-d+2*d^2 ≤ s+2*t
  improved : 4*h*(1-h)+d ≤ s+4*t

structure EvenLoss (h s t d q : ℝ) : Prop where
  floor : baseline h s q < 0
  top : special h s d q < 0
  even : margin h s t q + gap h q*s/2 < 0

structure SingleLoss (h s t d q : ℝ) : Prop where
  floor : baseline h s q < 0
  top : special h s d q < 0
  single : margin h s t q + gap h q*(s-d) < 0
  tilted : margin h s t q + gap h q*(s-d) + tilt h d q*(2*d-s) < 0

structure CapLoss (h s d q : ℝ) : Prop where
  capless : baseline h s q+(cap-limit)*d < 0
  condition : 2*(cap-q)+5*(h-limit)/3 ≤ d


end Frankl.TripleFC
