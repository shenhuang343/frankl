module

public import Frankl.QuarterMinima

/-!
# Linear sparsity of the triples on every subground
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows Avoidance SixTail

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def supersets (V X : Finset α) := (V \ X).powerset.image (fun Z => X ∪ Z)

lemma size_supersets (s : X ⊆ V) : #(supersets V X) = 2^(#V-#X) := by
  unfold supersets
  have t (Z : Finset α) (e : Z ∈ (V \ X).powerset) : (X ∪ Z) \ X = Z := by
    ext j
    simp only [mem_sdiff,mem_union]
    exact ⟨fun p => p.1.resolve_left p.2,fun p =>
      ⟨Or.inr p,(mem_sdiff.mp (mem_powerset.mp e p)).2⟩⟩
  rw [card_image_of_injOn,card_powerset,card_sdiff_of_subset s]
  intro Y y Z z e
  exact (t _ y).symm.trans ((congrArg (fun J => J \ X) e).trans (t _ z))

lemma above (m : Z ∈ supersets V X) (h : X ⊆ V) : X ⊆ Z ∧ Z ⊆ V := by
  obtain ⟨U,u,rfl⟩ := mem_image.mp m
  exact ⟨subset_union_left,union_subset h ((mem_powerset.mp u).trans sdiff_subset)⟩

lemma shadow_pair (x : X ∈ P) (y : Y ∈ P) (e : X ⊆ V) (f : Y ⊆ V)
    (a : #X = 3) (b : #Y = 3) (d : X ≠ Y) (u : i ∈ X) (v : i ∈ Y) :
    2^#V ≤ 6*#(SixTail.upper P V i) := by
  obtain ⟨j,h,q⟩ := not_subset.mp (show ¬ X ⊆ Y from fun g =>
    d (eq_of_subset_of_card_le g (by omega)))
  have l : Y ⊆ V.erase j := subset_erase.mpr ⟨f,q⟩
  have c : Disjoint (supersets V X) (supersets (V.erase j) Y) :=
    disjoint_left.mpr fun Z z t => notMem_erase j V ((above t l).2 ((above z e).1 h))
  have t : supersets V X ∪ supersets (V.erase j) Y ⊆ SixTail.upper P V i := by
    intro Z z
    rcases mem_union.mp z with w|w
    · exact mem_filter.mpr ⟨mem_powerset.mpr (above w e).2,X,x,u,(above w e).1⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr ((above w l).2.trans (erase_subset ..)),Y,y,v,(above w l).1⟩
  have n := card_le_card t
  rw [card_union_of_disjoint c,size_supersets e,size_supersets l,a,b] at n
  have g := card_le_card l
  have k := card_erase_add_one (e h)
  have eq : 2^(#V-3)=2*2^(#(V.erase j)-3) := by
    rw [← pow_succ',show #(V.erase j)-3+1=#V-3 by omega]
  have w : 2^#V=16*2^(#(V.erase j)-3) := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 4+(#(V.erase j)-3)=#V by omega]
  omega

def triples (P : CubeFamily α) := P.filter (fun X => #X=3)

lemma peel (r : Reduces P) (s : P ⊆ V.powerset) (p : V.Nonempty) :
    ∃ i ∈ V, degree (triples P) i ≤ 1 := by
  obtain ⟨i,u,h⟩ := (usable P).mp r V p
  refine ⟨i,u,?_⟩
  by_contra! d
  obtain ⟨X,x,Y,y,n⟩ := one_lt_card.mp d
  obtain ⟨t,a⟩ := mem_filter.mp x
  obtain ⟨w,b⟩ := mem_filter.mp y
  obtain ⟨x0,x1⟩ := mem_filter.mp t
  obtain ⟨y0,y1⟩ := mem_filter.mp w
  exact h.not_ge (shadow_pair x0 y0 (mem_powerset.mp (s x0)) (mem_powerset.mp (s y0))
    x1 y1 n a b)

theorem sparse_triples {P : CubeFamily α} {V : Finset α} (r : Reduces P) (s : P ⊆ V.powerset) (p : 2 ≤ #V) :
    #(triples P)+2 ≤ #V := by
  rcases p.eq_or_lt with z|z
  · have t : triples P = ∅ := filter_eq_empty_iff.mpr fun X x => by
      have := card_le_card (mem_powerset.mp (s x))
      omega
    rw [t,card_empty]
    omega
  obtain ⟨i,u,h⟩ := peel r s (card_pos.mp (by omega))
  have k := card_erase_add_one u
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have t := sparse_triples (downward r inter_subset_left) a (by omega)
  have l : {Y ∈ triples P | i ∉ Y} ⊆ triples (P ∩ (V.erase i).powerset) := by
    intro Y y
    obtain ⟨w,n⟩ := mem_filter.mp y
    obtain ⟨v,b⟩ := mem_filter.mp w
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨v,mem_powerset.mpr
      (subset_erase.mpr ⟨mem_powerset.mp (s v),n⟩)⟩,b⟩
  have := card_le_card l
  have := card_filter_add_card_filter_not (s:=triples P) (fun Y => i ∈ Y)
  unfold degree at h
  omega
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.QuarterMean
