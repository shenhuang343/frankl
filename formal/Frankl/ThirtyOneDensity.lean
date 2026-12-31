module

public import Frankl.ThirtyOneZones

/-!
# Frankl completeness at density 31/128 from five marked columns
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

theorem Counts.weighted (p : Counts V A C D R F G q x) (r : Rising V D) (n : 6 ≤ #V) :
    x*(1-QuarterFC.level V D) ≤ dot V (QuarterFC.direction V D) q := by
  by_contra! v
  obtain ⟨j,d,e,y⟩ := find_shape ⟨p.fit,r⟩ n
  have a := y.head
  subst d
  have w : Shortfall V j (QuarterFC.direction V D) q (fun i => QuarterFC.loss A F i/2^#V)
      (fun i => tilted A F D i/2^#V) (fun i => QuarterFC.excess D C G i/2^#V)
      (QuarterFC.level V D) (QuarterFC.direction V D j) e (PairFC.rim V D) (PairFC.square V D)
      x (QuarterFC.level V D-QuarterFC.level V C) (QuarterFC.level V D-QuarterFC.level V R) :=
    ⟨y,p.terms y.here,v⟩
  obtain ⟨_,_,z⟩ := w.assign
  exact z.impossible

theorem Sample.faces (p : Sample V P) : FaceTest V P (fee V P) := by
  intro i hi B a r
  have b : B ⊆ (V.erase i).powerset := a.trans (filter_subset ..)
  have u := rising_model b r
  have y := p.gives hi (lifted_model hi a) u SingleFace.fit
  have n : 6 ≤ #(V.erase i) := by have := p.size; have := card_erase_add_one hi; omega
  exact QuarterFC.model_cost b r (y.weighted u n)

theorem Sample.complete (p : Sample V P) : FC V P := p.sufficient p.faces

/-- Only the marked rows are counted. The extension may have arbitrary outside columns. -/
theorem prescribed (n : 5 ≤ #V) (d : 31*2^#V ≤ 128*#(P ∩ V.powerset)) : FC V P := by
  by_contra f
  obtain ⟨W,w,A,a,p⟩ := minimal_sample n d f
  exact f (subfamily p.complete w a)

/-- Count distinct internal unions, including the empty union. -/
theorem generated (n : 5 ≤ #V) (d : 31*2^#V ≤ 128*#(unions P ∩ V.powerset)) :
    FC V P := QuarterFC.from_unions (prescribed n d)

theorem sparse (f : ¬ FC V P) (w : W ⊆ V) (n : 5 ≤ #W) :
    128*#(unions P ∩ W.powerset) < 31*2^#W :=
  lt_of_not_ge fun s => f (subfamily (generated n s) w Subset.rfl)

theorem strict_without_empty (n : 5 ≤ #V) (d : 31*2^#V ≤ 128*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,hi,t⟩ := QuarterFC.augmented_fc (prescribed n d) c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,hi,t⟩


end Frankl.NearQuarter
