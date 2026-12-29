module

public import Frankl.PatternCriterion

/-!
# The internal algebra when the residual family has no nonempty row
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Supported (P : CubeFamily α) := ∀ Y ∈ P, Y ⊆ covered P

lemma short_subset (d : Deletable P) (a : Supported P) (y : Y ∈ P)
    (u : i ∈ Y) : ∃ X ∈ P, #X ≤ 2 ∧ i ∈ X ∧ X ⊆ Y := by
  obtain ⟨j,_,m⟩ := d.choose_mate (a _ y u)
  exact ⟨_,m.1,two_le ..,mem_insert_self ..,insert_subset_iff.mpr
    ⟨u,singleton_subset_iff.mpr (m.implication d y (a _ y) u)⟩⟩

theorem all_differences (d : Deletable P) (a : Supported P) (x : X ∈ P) (y : Y ∈ P) :
    Y \ X ∈ P := by
  let S := P.filter (fun Z => #Z ≤ 2 ∧ Z ⊆ X)
  have e : S.biUnion id = X := by
    ext i
    constructor
    · intro u
      obtain ⟨Z,z,h⟩ := mem_biUnion.mp u
      exact (mem_filter.mp z).2.2 h
    intro u
    obtain ⟨Z,z,b,w,g⟩ := short_subset d a x u
    exact mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨z,b,g⟩,w⟩
  have v := d.remove (show S ⊆ P from filter_subset ..) (fun _ z => (mem_filter.mp z).2.1) y
  rwa [e] at v

lemma omit_column (d : Deletable P) (a : Supported P) (c : Joined P) (i : α) :
    Deletable (P.filter (i ∉ ·)) ∧ Supported (P.filter (i ∉ ·)) ∧
      Joined (P.filter (i ∉ ·)) := by
  constructor
  · intro X x b Y y
    obtain ⟨h,u⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨d X (mem_filter.mp x).1 b Y h,fun z => u (mem_sdiff.mp z).1⟩
  constructor
  · intro Y y l u
    obtain ⟨h,g⟩ := mem_filter.mp y
    obtain ⟨X,x,b,z,r⟩ := short_subset d a h u
    exact mem_covered.mpr ⟨X,mem_filter.mpr ⟨x,fun v => g (r v)⟩,b,z⟩
  intro X x Y y
  obtain ⟨k,v⟩ := mem_filter.mp x
  obtain ⟨l,w⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨c _ k _ l,fun h => (mem_union.mp h).elim v w⟩

lemma half_count (d : Deletable P) (a : Supported P) (c : Joined P) (hi : i ∈ covered P) :
    #P = 2*#(P.filter (i ∉ ·)) := by
  obtain ⟨j,_,m⟩ := d.choose_mate hi
  have u : P.filter (i ∈ ·) = P.filter (j ∈ ·) := by
    ext X
    rw [mem_filter,mem_filter]
    exact ⟨fun w => ⟨w.1,m.implication d w.1 (a _ w.1) w.2⟩,
      fun w => ⟨w.1,m.symm.implication d w.1 (a _ w.1) w.2⟩⟩
  have v := pair_total c d m.1
  unfold occurs at v
  rw [← u] at v
  have := card_filter_add_card_filter_not (s:=P) (fun X => i ∈ X)
  omega

theorem short_power (d : Deletable P) (a : Supported P) (c : Joined P) (e : ∅ ∈ P) :
    ∃ k : ℕ, #P = 2^k := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases z : ∀ X ∈ P, X = ∅
    · have t : P = {∅} := Subset.antisymm (fun _ x => mem_singleton.mpr (z _ x))
        (singleton_subset_iff.mpr e)
      exact ⟨0,by simp [t]⟩
    push Not at z
    obtain ⟨X,x,g⟩ := z
    obtain ⟨i,u⟩ := g
    have l : P.filter (i ∉ ·) ⊂ P :=
      ⟨filter_subset ..,fun w => (mem_filter.mp (w x)).2 u⟩
    obtain ⟨b,t,k⟩ := omit_column d a c i
    obtain ⟨n,h⟩ := ih _ l b t k (mem_filter.mpr ⟨e,notMem_empty i⟩)
    exact ⟨n+1,by rw [half_count d a c (a _ x u),h,pow_succ,mul_comm]⟩

end Frankl.AtomFC
