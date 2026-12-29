module

public import Frankl.DenseInfimum

/-!
# Extending the exact bound by projection to density one fifth
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- This table supplements SmallFirst. Each variable except T is a count. -/
structure Plan (N h y b T : ℝ) : Prop where
  p21 : 12/100*h ≤ y → 21/10*b-T ≤ 78/1000*N
  a20 : 12/100*h ≤ y → 2*b-T ≤ 60/1000*N
  a18 : 9/5*b-T ≤ 505/10000*N
  b18 : 12/100*h ≤ y → 9/5*b-T ≤ 365/10000*N
  c18 : 14/100*h ≤ y → 9/5*b-T ≤ 26/1000*N
  y28 : y ≤ 21/100*N → 14/5*b-T ≤ 2255/10000*N
  z28 : y ≤ 24/100*N → 14/5*b-T ≤ 252/1000*N

structure Inputs (α : Type*) [DecidableEq α] : Prop where
  first : SmallFirst α
  more : ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    Plan (2^#V) #(cone V B) #(FullRows.inside V B) #B (surplus V B)

structure Score (N h y b T : ℝ) : Prop extends Plan N h y b T where
  pos : 0 < N
  low : 11/5*b-T ≤ 1/10*N
  endpoint : 3*b-T ≤ h
  bound : 3*h ≤ N

variable {N a b T E h y x X : ℝ}

lemma Score.upper (s : Score N h y b T) :
    14/5*b-T ≤ 11/40*N ∧ 14/5*b-T ≤ 3/4*h+1/40*N := by
  constructor <;> linarith only [s.low,s.endpoint,s.bound]

structure Pair (N h y x X : ℝ) : Prop where
  yn : 0 ≤ h
  one : ∀ {d : ℝ}, d*N ≤ x → d*h ≤ y
  sum : ∀ {d : ℝ}, d*N ≤ x → d*h+y ≤ X

theorem across_pair (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (s : Stable A B) :
    Pair (2^#V) #(cone V B) #(FullRows.inside V B) #(FullRows.inside V A)
      #(FullRows.inside (insert i V) (stack i A B)) := by
  have t := correlation (A:=A) b
  rw [bridge s] at t
  have q := projection hi a b s
  refine ⟨by positivity,fun e => q.below e,?_⟩
  intro d k
  rw [stacked a b hi,stack_size hi (inter_subset_left.trans (FullRows.high V A).1)
    (FullRows.high V B).1,Nat.cast_add]
  apply add_le_add_left
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^#V)
  have g : (#(FullRows.inside V A):ℝ)*#(cone V B) ≤
      (#(FullRows.inside V A ∩ FullRows.inside V B):ℝ)*2^#V := by exact_mod_cast t
  linarith only [g,mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ #(cone V B) by positivity)]


structure Base (N a E x : ℝ) : Prop where
  four : E+4*a ≤ 2/3*N
  size : 3*a ≤ N
  full : 2*a-7/15*N ≤ x
  alt : 884/1000*N < E+24/5*a → E+16/5*a ≤ 5/12*N

structure Lower (N a E x : ℝ) : Prop extends Base N a E x where
  low : E+16/5*a ≤ 5/12*N
  first : 5797/10000*N < E+19/5*a → 12/100*N ≤ x
  last : 5937/10000*N < E+19/5*a → 14/100*N ≤ x

lemma force12 (s : Score N h y b T) (g : Base N a E x) (p : Pair N h y x X)
    (e : 5797/10000*(2*N) < E+24/5*a+(14/5*b-T)) :
    12/100*(2*N) ≤ X := by
  obtain ⟨z,q⟩ := s.upper
  have r : E+24/5*a ≤ 14/15*N := by linarith only [g.four,g.size]
  have u : 21/100*N < y := by
    by_contra! f
    linarith only [r,e,s.y28 f,s.pos]
  have l := g.alt (by linarith only [e,z,s.pos])
  have d : 118/1000*N ≤ x := by linarith only [e,z,l,g.full]
  linarith only [p.sum d,e,q,r,u,s.pos]

lemma force14 (s : Score N h y b T) (g : Base N a E x) (p : Pair N h y x X)
    (e : 5937/10000*(2*N) < E+24/5*a+(14/5*b-T)) :
    14/100*(2*N) ≤ X := by
  obtain ⟨z,q⟩ := s.upper
  have r : E+24/5*a ≤ 14/15*N := by linarith only [g.four,g.size]
  have u : 24/100*N < y := by
    by_contra! f
    linarith only [r,e,s.z28 f,s.pos]
  have l := g.alt (by linarith only [e,z,s.pos])
  have d : 15/100*N ≤ x := by linarith only [e,z,l,g.full,s.pos]
  linarith only [p.sum d,e,q,r,u,s.pos]


structure Bounds (N m F : ℝ) : Prop where
  early : F+31/10*m ≤ 389/1000*N
  main : F+3*m ≤ 109/300*N
  last : F+14/5*m ≤ 3151/10000*N

lemma use_lower (s : Score N h y b T) (p : Pair N h y x X) (g : Lower N a E x) :
    Bounds (2*N) (a+b) (E+a-(T+b)) := by
  constructor
  · by_contra! e
    have u : 12/100*N ≤ x := by linarith only [e,s.a18,s.low,g.low,g.full,s.pos]
    linarith only [e,g.size,g.four,s.p21 (p.one u)]
  · by_contra! e
    have u : 12/100*N ≤ x := by linarith only [e,s.a18,s.low,g.low,g.full,s.pos]
    linarith only [e,g.four,s.a20 (p.one u)]
  by_contra! e
  have d := g.first (by linarith only [e,s.a18])
  have f := g.last (by linarith only [e,s.b18 (p.one d)])
  linarith only [e,g.four,g.low,s.c18 (p.one f),s.pos]

theorem scores (s : Inputs α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (h : Stable A B) (d : 3*#(cone V B) ≤ 2^#V) (c : Controls V A B) :
    Score (2^#V) #(cone V B) #(FullRows.inside V B) #B (surplus V B) :=
  ⟨s.more V A B a p h d c,by positivity,tenth s.first a p h d c,
    at_three p h.1 d,by exact_mod_cast d⟩

end Frankl.DenseLimit
