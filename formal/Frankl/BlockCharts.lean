module

public import Frankl.BlockScores

/-!
# The local estimates and their projections
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- The new tables. Each quantity on a face is a count. -/
structure Charts (N h y z b T : ℝ) : Prop where
  B17a : (117/100)*b-T ≤ (99/5000)*N
  B17b : (1/40)*h ≤ y → (23/400)*h ≤ z → (117/100)*b-T ≤ (33/2000)*N
  B17c : (33/1000)*h ≤ y → (7/100)*h ≤ z → (117/100)*b-T ≤ (23/2000)*N
  B17d : (1/25)*h ≤ y → (17/200)*h ≤ z → (117/100)*b-T ≤ (1/200)*N
  B17e : (43/1000)*h ≤ y → (19/200)*h ≤ z → (117/100)*b-T ≤ (1/500)*N
  B17n : N ≤ 64*h → (23/500)*h ≤ y → (1/10)*h ≤ z → (117/100)*b-T ≤ 0*N
  B17q : (9/250)*h ≤ y → (3/40)*h ≤ z → (117/100)*b-T ≤ (39/5000)*N
  B17t : (3/100)*h ≤ y → (13/200)*h ≤ z → (117/100)*b-T ≤ (13/1000)*N
  D17 : (3/25)*h ≤ y → y ≤ (23/200)*N → (217/100)*b-T ≤ (73/800)*N
  D17a : y ≤ (23/200)*N → (217/100)*b-T ≤ (47/500)*N
  D17r : h ≤ (1/4)*N → (217/100)*b-T ≤ (9/125)*N
  D17s : h ≤ (3/10)*N → (217/100)*b-T ≤ (79/1000)*N
  D17t : h ≤ (1/5)*N → (217/100)*b-T ≤ (1/25)*N
  D17v : h ≤ (23/100)*N → (217/100)*b-T ≤ (57/1000)*N
  B40n : N ≤ 64*h → (11/100)*h ≤ y → (7/5)*b-T ≤ 0*N
  B40q : (6/125)*h ≤ y → (1/10)*h ≤ z → (7/5)*b-T ≤ (79/5000)*N
  B40r : (11/200)*h ≤ y → (11/100)*h ≤ z → (7/5)*b-T ≤ (119/10000)*N
  B40t : (39/1000)*h ≤ y → (2/25)*h ≤ z → (7/5)*b-T ≤ (19/1000)*N
  D40b : y ≤ (3/50)*N → (12/5)*b-T ≤ (129/1000)*N
  D40r : h ≤ (6/25)*N → (12/5)*b-T ≤ (79/1000)*N
  D40s : h ≤ (3/10)*N → y ≤ (11/50)*N → (12/5)*b-T ≤ (23/200)*N
  D40t : h ≤ (11/40)*N → y ≤ (11/50)*N → (12/5)*b-T ≤ (13/125)*N
  D40v : h ≤ (8/25)*N → y ≤ (11/50)*N → (12/5)*b-T ≤ (51/400)*N
  D40y : y ≤ (11/50)*N → (12/5)*b-T ≤ (67/500)*N
  B60l : (7/200)*h ≤ y → (2/25)*h ≤ z → (8/5)*b-T ≤ (33/1000)*N
  B60n : (39/500)*h ≤ y → (27/200)*h ≤ z → (8/5)*b-T ≤ (13/500)*N
  B60q : (13/250)*h ≤ y → (8/5)*b-T ≤ (3/100)*N
  B60s : (13/100)*h ≤ y → (8/5)*b-T ≤ (17/2500)*N
  B60w : (1/8)*h ≤ y → (17/100)*h ≤ z → (8/5)*b-T ≤ (17/2000)*N
  D60q : h ≤ (6/25)*N → (13/5)*b-T ≤ (103/1000)*N
  D60s : h ≤ (3/10)*N → y ≤ (9/40)*N → (13/5)*b-T ≤ (4/25)*N
  D60v : y ≤ (11/100)*N → (13/5)*b-T ≤ (859/5000)*N
  D60y : y ≤ (9/40)*N → (13/5)*b-T ≤ (9/50)*N

structure Data (α : Type*) [DecidableEq α] : Prop where
  sparse : SignedGap.Inputs α
  extra : ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    Plan (2^#V) #(cone V B) #(FullRows.inside V B) #B (surplus V B)
  charts : ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    Charts (2^#V) #(cone V B) #(FullRows.inside V B) #(small V B 2) #B (surplus V B)

theorem Data.dense (rule : Data α) : DenseLimit.Inputs α :=
  ⟨from_quarter rule.sparse.earlier,rule.extra⟩

structure Outside (N a z b T : ℝ) : Prop where
  plain40 : 7/5*b-T ≤ 276/10000*N
  plain60 : 8/5*b-T ≤ 3684/100000*N
  cond60 : 11/100*N ≤ a → 8/5*b-T ≤ 255/10000*N
  B17a : (117/100)*b-T ≤ (99/5000)*N
  B17b : (1/40)*N ≤ a → (23/400)*N ≤ z → (117/100)*b-T ≤ (33/2000)*N
  B17c : (33/1000)*N ≤ a → (7/100)*N ≤ z → (117/100)*b-T ≤ (23/2000)*N
  B17d : (1/25)*N ≤ a → (17/200)*N ≤ z → (117/100)*b-T ≤ (1/200)*N
  B17e : (43/1000)*N ≤ a → (19/200)*N ≤ z → (117/100)*b-T ≤ (1/500)*N
  B17n : (23/500)*N ≤ a → (1/10)*N ≤ z → (117/100)*b-T ≤ 0*N
  B17q : (9/250)*N ≤ a → (3/40)*N ≤ z → (117/100)*b-T ≤ (39/5000)*N
  B17t : (3/100)*N ≤ a → (13/200)*N ≤ z → (117/100)*b-T ≤ (13/1000)*N
  B40n : (11/100)*N ≤ a → (7/5)*b-T ≤ 0*N
  B40q : (6/125)*N ≤ a → (1/10)*N ≤ z → (7/5)*b-T ≤ (79/5000)*N
  B40r : (11/200)*N ≤ a → (11/100)*N ≤ z → (7/5)*b-T ≤ (119/10000)*N
  B40t : (39/1000)*N ≤ a → (2/25)*N ≤ z → (7/5)*b-T ≤ (19/1000)*N
  B60l : (7/200)*N ≤ a → (2/25)*N ≤ z → (8/5)*b-T ≤ (33/1000)*N
  B60n : (39/500)*N ≤ a → (27/200)*N ≤ z → (8/5)*b-T ≤ (13/500)*N
  B60q : (13/250)*N ≤ a → (8/5)*b-T ≤ (3/100)*N
  B60s : (13/100)*N ≤ a → (8/5)*b-T ≤ (17/2500)*N
  B60w : (1/8)*N ≤ a → (17/100)*N ≤ z → (8/5)*b-T ≤ (17/2000)*N

structure Within (N h y x b T : ℝ) : Prop where
  all17 : 217/100*b-T ≤ 47/500*N
  cond17 : 3/25*N ≤ x → 217/100*b-T ≤ 73/800*N
  all40 : 12/5*b-T ≤ 19/120*N
  all60 : 13/5*b-T ≤ 13/60*N
  D17r : h ≤ (1/4)*N → (217/100)*b-T ≤ (9/125)*N
  D17s : h ≤ (3/10)*N → (217/100)*b-T ≤ (79/1000)*N
  D17t : h ≤ (1/5)*N → (217/100)*b-T ≤ (1/25)*N
  D17v : h ≤ (23/100)*N → (217/100)*b-T ≤ (57/1000)*N
  D40b : y ≤ (3/50)*N → (12/5)*b-T ≤ (129/1000)*N
  D40r : h ≤ (6/25)*N → (12/5)*b-T ≤ (79/1000)*N
  D40s : h ≤ (3/10)*N → y ≤ (11/50)*N → (12/5)*b-T ≤ (23/200)*N
  D40t : h ≤ (11/40)*N → y ≤ (11/50)*N → (12/5)*b-T ≤ (13/125)*N
  D40v : h ≤ (8/25)*N → y ≤ (11/50)*N → (12/5)*b-T ≤ (51/400)*N
  D40y : y ≤ (11/50)*N → (12/5)*b-T ≤ (67/500)*N
  D60q : h ≤ (6/25)*N → (13/5)*b-T ≤ (103/1000)*N
  D60s : h ≤ (3/10)*N → y ≤ (9/40)*N → (13/5)*b-T ≤ (4/25)*N
  D60v : y ≤ (11/100)*N → (13/5)*b-T ≤ (859/5000)*N
  D60y : y ≤ (9/40)*N → (13/5)*b-T ≤ (9/50)*N


theorem interior (rule : Data α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (s : Stable A B) (d : 3*#(cone V B) ≤ 2^#V) (j : Controls V A B)
    (hi : i ∉ V) :
    Within (2^#V) #(cone V B) #(FullRows.inside V B) #(FullRows.inside V A) #B (surplus V B) := by
  have c := rule.charts V A B a p s d j
  have w := scores rule.dense a p s d j
  have m := projection hi a p s
  constructor
  · rcases le_total (#(FullRows.inside V B):ℝ) (115/1000*2^#V) with t|t
    · exact c.D17a (by linarith only [t])
    linarith only [large_first p s d t,w.pos]
  · intro v
    rcases le_total (#(FullRows.inside V B):ℝ) (115/1000*2^#V) with t|t
    · exact c.D17 (m.below v) (by linarith only [t])
    exact large_first p s d t
  · linarith only [w.low,w.endpoint,w.bound]
  · linarith only [w.low,w.endpoint,w.bound]
  · exact c.D17r
  · exact c.D17s
  · exact c.D17t
  · exact c.D17v
  · exact c.D40b
  · exact c.D40r
  · exact c.D40s
  · exact c.D40t
  · exact c.D40v
  · exact c.D40y
  · exact c.D60q
  · exact c.D60s
  · exact c.D60v
  · exact c.D60y

theorem exterior (rule : Data α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (s : Stable A B) (d : 3*#(cone V B) ≤ 2^#V) (j : Controls V A B)
    (hi : i ∉ V) :
    Outside (2^#V) #(FullRows.inside V A) #(small V A 2) #B (surplus V B) := by
  have c := rule.charts V A B a p s d j
  have w := scores rule.dense a p s d j
  have m := projection hi a p s
  have v := rule.sparse.earlier
  have e := v.plain V A B a p s d j
  have o := v.extra V A B a p s d j
  constructor
  · linarith only [e.base,o.q5]
  · linarith only [e.base,w.a18,w.pos]
  · intro x
    linarith only [o.h3x (m.below x),w.a18]
  · exact c.B17a
  · intro x z
    exact c.B17b (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B17c (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B17d (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B17e (m.below x) (cross_volume p s z)
  · intro x z
    rcases le_total ((2:ℝ)^#V) (64*#(cone V B)) with h|h
    · exact c.B17n h (m.below x) (cross_volume p s z)
    have ht := tiny p s.1 (by exact_mod_cast h) (by linarith only [m.below x,m.nonneg])
    linarith only [ht,show 0 ≤ (#B:ℝ) by positivity]
  · intro x z
    exact c.B17q (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B17t (m.below x) (cross_volume p s z)
  · intro x
    rcases le_total ((2:ℝ)^#V) (64*#(cone V B)) with h|h
    · exact c.B40n h (m.below x)
    have ht := tiny p s.1 (by exact_mod_cast h) (by linarith only [m.below x,m.nonneg])
    linarith only [ht,show 0 ≤ (#B:ℝ) by positivity]
  · intro x z
    exact c.B40q (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B40r (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B40t (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B60l (m.below x) (cross_volume p s z)
  · intro x z
    exact c.B60n (m.below x) (cross_volume p s z)
  · intro x
    exact c.B60q (m.below x)
  · intro x
    exact c.B60s (m.below x)
  · intro x z
    exact c.B60w (m.below x) (cross_volume p s z)

end Frankl.SmallBlocks
