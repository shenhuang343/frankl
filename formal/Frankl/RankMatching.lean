module

public import Frankl.StopRanks
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Matching absent incidences to new present incidences

For a family H, an absent incidence (Y,j) can be sent to (X,i) with
Y a subset of X and i in X but outside Y. The two coordinates need not
be the same. The necessary and sufficient tests are precisely the exit
inequalities on relative upper families. At a stop every test holds.
-/

@[expose] public section
namespace Frankl.RankMatching
open Finset LocalWeights StoppedFibre

abbrev Cell (α : Type*) := (_X : Finset α) × α

variable {α : Type*} [DecidableEq α] {P H T : CubeFamily α}
variable {V X Y : Finset α}

def holes (V : Finset α) (H : CubeFamily α) : Finset (Cell α) :=
  H.sigma fun X => V \ X

def targets (T : CubeFamily α) : Finset (Cell α) :=
  T.sigma fun X => X \ RankBoundary.forced T X

def options (H : CubeFamily α) (Y : Finset α) : Finset (Cell α) :=
  H.sigma fun X => if Y ⊆ X then X \ Y else ∅

def Upper (H T : CubeFamily α) : Prop :=
  T ⊆ H ∧ ∀ Y ∈ T, ∀ X ∈ H, Y ⊆ X → X ∈ T

def Match (V : Finset α) (H : CubeFamily α) : Prop :=
  ∃ f : ↥(holes V H) → Cell α, Function.Injective f ∧
    ∀ a, (f a).1 ∈ H ∧ a.val.1 ⊆ (f a).1 ∧ (f a).2 ∈ (f a).1 \ a.val.1

def Tests (V : Finset α) (H : CubeFamily α) : Prop :=
  ∀ T, Upper H T → (∑ X ∈ T, (#(RankBoundary.forced T X):ℤ)) ≤ ∑ X ∈ T, bill V X

lemma option_iff (a : Cell α) :
    a ∈ options H Y ↔ a.1 ∈ H ∧ Y ⊆ a.1 ∧ a.2 ∈ a.1 \ Y := by
  rw [options,mem_sigma]
  split <;> simp_all

lemma target_iff (a : Cell α) : a ∈ targets T ↔
    a.1 ∈ T ∧ ∃ Y ∈ T, Y ⊆ a.1 ∧ a.2 ∈ a.1 \ Y := by
  rw [targets,mem_sigma,mem_sdiff,RankBoundary.forced,mem_filter]
  constructor
  · rintro ⟨x,i,n⟩
    have b : ¬ ∀ Y ∈ T, Y ⊆ a.1 → a.2 ∈ Y := fun h => n ⟨i,h⟩
    push Not at b
    obtain ⟨Y,y,sub,miss⟩ := b
    exact ⟨x,Y,y,sub,mem_sdiff.mpr ⟨i,miss⟩⟩
  rintro ⟨x,Y,y,sub,i⟩
  exact ⟨x,(mem_sdiff.mp i).1,fun h => (mem_sdiff.mp i).2 (h.2 Y y sub)⟩

lemma count (t : T ⊆ V.powerset) :
    #(holes V T) ≤ #(targets T) ↔
      (∑ X ∈ T, (#(RankBoundary.forced T X):ℤ)) ≤ ∑ X ∈ T, bill V X := by
  have e : (#(targets T):ℤ) - #(holes V T) =
      (∑ X ∈ T, bill V X) - ∑ X ∈ T, (#(RankBoundary.forced T X):ℤ) := by
    rw [targets,holes,card_sigma,card_sigma,Nat.cast_sum,Nat.cast_sum,
      ← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro X hx
    have a := card_sdiff_add_card_eq_card (mem_powerset.mp (t hx))
    have b := card_sdiff_add_card_eq_card (show RankBoundary.forced T X ⊆ X from filter_subset _ _)
    unfold bill
    omega
  omega

lemma preserved (st : Stable P H) (up : Upper H T) : Stable P T := by
  constructor
  · intro A a B b
    exact up.2 _ a _ (st.1 _ (up.1 a) _ (up.1 b)) subset_union_left
  intro A a B b
  exact up.2 _ a _ (st.2 _ (up.1 a) _ b) subset_union_left

theorem sufficient (h : H ⊆ V.powerset) (test : Tests V H) : Match V H := by
  let L := holes V H
  let next := fun a : ↥L => options H a.val.1
  have hall (D : Finset ↥L) : #D ≤ #(D.biUnion next) := by
    let T := H.filter fun X => ∃ a ∈ D, a.val.1 ⊆ X
    have up : Upper H T := by
      refine ⟨filter_subset _ _,?_⟩
      intro Y y X x sub
      obtain ⟨_,a,d,u⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨x,a,d,u.trans sub⟩
    have inT (a : ↥L) (d : a ∈ D) : a.val.1 ∈ T :=
      mem_filter.mpr ⟨(mem_sigma.mp a.property).1,a,d,Subset.rfl⟩
    have d : #D ≤ #(holes V T) := by
      refine card_le_card_of_injOn Subtype.val ?_ (Set.injOn_of_injective Subtype.val_injective)
      exact fun a ha => mem_sigma.mpr ⟨inT a ha,(mem_sigma.mp a.property).2⟩
    have u : targets T ⊆ D.biUnion next := by
      intro b hb
      obtain ⟨x,Y,y,sub,i⟩ := (target_iff b).mp hb
      obtain ⟨_,a,da,r⟩ := mem_filter.mp y
      exact mem_biUnion.mpr ⟨a,da,(option_iff b).mpr
        ⟨up.1 x,r.trans sub,sdiff_subset_sdiff_right _ r i⟩⟩
    exact d.trans (((count (up.1.trans h)).mpr (test T up)).trans (card_le_card u))
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' next).mp hall
  exact ⟨f,inj,fun a => (option_iff _).mp (ok a)⟩

theorem necessary (h : H ⊆ V.powerset) (m : Match V H) : Tests V H := by
  obtain ⟨f,inj,ok⟩ := m
  intro T up
  have sub : holes V T ⊆ holes V H := by
    intro a ha
    exact mem_sigma.mpr ⟨up.1 (mem_sigma.mp ha).1,(mem_sigma.mp ha).2⟩
  rw [← count (up.1.trans h),← card_attach]
  let send := fun a : ↥(holes V T) => f ⟨a.val,sub a.property⟩
  refine card_le_card_of_injOn send ?_ ?_
  · intro a _
    obtain ⟨x,u,i⟩ := ok ⟨a.val,sub a.property⟩
    have y := (mem_sigma.mp a.property).1
    exact (target_iff _).mpr ⟨up.2 _ y _ x u,_,y,u,i⟩
  intro a _ b _ e
  exact Subtype.ext (congrArg (fun z : ↥(holes V H) => z.val) (inj e))

theorem iff_tests (h : H ⊆ V.powerset) : Match V H ↔ Tests V H :=
  ⟨necessary h,sufficient h⟩

theorem exists_matching (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H) :
    Match V H :=
  sufficient h (fun _ up => StopRanks.boundary s _ (up.1.trans h) (preserved st up))

end Frankl.RankMatching
