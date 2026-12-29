module

public import Frankl.PentagonPairs
public import Frankl.TripleLimit

/-!
# Directions forced by the presence of one or two pairs
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

lemma Spread.copies (v : Spread V D) (x : X ∈ rankRows D 2) :
    #(supersets V X) = 8 ∧ supersets V X ⊆ D := by
  obtain ⟨y,b⟩ := mem_filter.mp x
  have t := mem_powerset.mp (v.fit y)
  refine ⟨by rw [size_supersets t,v.size,b];decide,fun Z z => ?_⟩
  obtain ⟨u,a⟩ := QuarterMean.above z t
  exact upward v.up y u a

lemma Spread.endpoint (v : Spread V D) (x : X ∈ rankRows D 2)
    (a : i ∈ X) (b : j ∈ X) (u : i ≠ j) : 9 ≤ #(col D i) := by
  have t := mem_powerset.mp (v.fit (mem_filter.mp x).1)
  have y : V.erase j ∉ supersets V X := fun z => notMem_erase j V
    ((QuarterMean.above z t).1 b)
  have f : insert (V.erase j) (supersets V X) ⊆ col D i := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr
      ⟨v.coatom j (t b),mem_erase.mpr ⟨u,t a⟩⟩,?_⟩
    exact fun _ z => mem_filter.mpr ⟨(v.copies x).2 z,(QuarterMean.above z t).1 a⟩
  have h := card_le_card f
  rwa [card_insert_of_notMem y,(v.copies x).1] at h

theorem Spread.single (v : Spread V D) (p : 1 ≤ #(rankRows D 2)) :
    ∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ 9 ≤ #(col D i) ∧ 9 ≤ #(col D j) := by
  obtain ⟨X,x⟩ := card_pos.mp p
  have t := mem_powerset.mp (v.fit (mem_filter.mp x).1)
  obtain ⟨i,a,j,b,e⟩ := one_lt_card.mp (show 1 < #X by rw [(mem_filter.mp x).2];decide)
  exact ⟨i,t a,j,t b,e,v.endpoint x a b e,v.endpoint x b a e.symm⟩

lemma super_inter (t : X ⊆ V) (s : Y ⊆ V) :
    supersets V X ∩ supersets V Y ⊆ supersets V (X ∪ Y) := by
  intro Z z
  obtain ⟨a,b⟩ := QuarterMean.above (mem_inter.mp z).1 t
  have u := union_subset a (QuarterMean.above (mem_inter.mp z).2 s).1
  exact mem_image.mpr ⟨Z \ (X ∪ Y),mem_powerset.mpr
    (sdiff_subset_sdiff b Subset.rfl),union_sdiff_of_subset u⟩

theorem Spread.double (v : Spread V D) (h : #D = 13) (p : 2 ≤ #(rankRows D 2)) :
    ∃ i ∈ V, 12 ≤ #(col D i) := by
  obtain ⟨X,x,Y,y,e⟩ := one_lt_card.mp p
  obtain ⟨a,b⟩ := mem_filter.mp x
  obtain ⟨c,d⟩ := mem_filter.mp y
  have t := mem_powerset.mp (v.fit a)
  have s := mem_powerset.mp (v.fit c)
  have w := card_le_card (super_inter t s)
  rw [size_supersets (union_subset t s),v.size] at w
  have m := union_lower b d e
  obtain ⟨f,g⟩ := v.copies x
  obtain ⟨k,l⟩ := v.copies y
  have r := card_union_add_card_inter (supersets V X) (supersets V Y)
  have q := card_le_card (union_subset g l)
  have u : 12 ≤ #(supersets V X ∪ supersets V Y) := by
    have o := Nat.pow_le_pow_right (n:=2) (by decide) (show 5-#(X ∪ Y) ≤ 2 by omega)
    omega
  obtain ⟨i,z⟩ := card_pos.mp (show 0 < #(X ∩ Y) by
    by_contra! n
    have eq : #(X ∪ Y) = 4 := by have := card_union_add_card_inter X Y;omega
    rw [eq] at w
    omega)
  obtain ⟨z₁,z₂⟩ := mem_inter.mp z
  refine ⟨i,t z₁,u.trans (card_le_card (union_subset ?_ ?_))⟩
  · exact fun _ w => mem_filter.mpr ⟨g w,(QuarterMean.above w t).1 z₁⟩
  exact fun _ w => mem_filter.mpr ⟨l w,(QuarterMean.above w s).1 z₂⟩

end Frankl.EndpointFC
