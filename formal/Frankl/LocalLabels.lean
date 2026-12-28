module

public import Frankl.LabelledMatch

/-!
# Different base conditions for different labels

R j is the set of free coordinates other than j. A request for j
requires all the other coordinates outside R j to be present in its row.
The shadow on the corresponding face need only cover one third, and
there is no condition on any label that has no request.
-/

@[expose] public section
namespace Frankl.Labelled
open Finset LocalWeights StopEvents RankMatching LabelFlow

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α} {V X Z R : Finset α} {j : α}

def good (P H : CubeFamily α) (j : α) (R : Finset α) :=
  R.powerset.filter fun Y => ∃ W ∈ P ∪ H, j ∈ W ∧ W ∩ R ⊆ Y

def Ready (P : CubeFamily α) (r : α → Finset α) (a : ↥(RankMatching.holes V H)) : Prop :=
  r a.val.2 ⊆ V.erase a.val.2 ∧
    2^#(r a.val.2) ≤ 3*#(good P H a.val.2 (r a.val.2)) ∧
    V \ insert a.val.2 (r a.val.2) ⊆ a.val.1

lemma opposite_face (V R : Finset α) (P H : CubeFamily α) (j : α) :
    #(good P H j R) ≤ #(R.powerset \ (avoid V P H j ∩ R.powerset)) := by
  refine card_le_card_of_injOn (fun Y => R \ Y) ?_ (dual_inj (filter_subset _ _))
  intro Y y
  obtain ⟨_,W,w,a,b⟩ := mem_filter.mp y
  have d : Disjoint (R \ Y) W := by
    exact disjoint_left.mpr fun _ m k =>
      (mem_sdiff.mp m).2 (b (mem_inter.mpr ⟨k,(mem_sdiff.mp m).1⟩))
  exact mem_sdiff.mpr ⟨mem_powerset.mpr sdiff_subset,fun m =>
    (mem_filter.mp (mem_inter.mp m).1).2 ⟨W,w,a,d⟩⟩

lemma face_rise (rv : R ⊆ V.erase j) (P H : CubeFamily α) :
    Rising R (avoid V P H j ∩ R.powerset) := by
  intro y hy i hi
  obtain ⟨a,b⟩ := mem_inter.mp hy
  exact mem_inter.mpr ⟨rising V P H j _ a _ (rv hi),
    mem_powerset.mpr (insert_subset_iff.mpr ⟨hi,mem_powerset.mp b⟩)⟩

lemma face_size (V : Finset α) (size : 2^#R ≤ 3*#(good P H j R)) :
    3*#(avoid V P H j ∩ R.powerset) ≤ 2*2^#R := by
  have a := opposite_face V R P H j
  have t := card_sdiff_add_card_eq_card
    (show avoid V P H j ∩ R.powerset ⊆ R.powerset from inter_subset_right)
  rw [card_powerset] at t
  omega

theorem active {r : α → Finset α} {S : Finset ↥(RankMatching.holes V H)}
    (a : ∀ p ∈ S, Ready P r p) :
    Active V (dual V H) (avoid V P H) (requests S) := by
  rintro j _ ⟨Z,_,t⟩
  obtain ⟨_,p,d,eq,_⟩ := mem_filter.mp t
  obtain ⟨rv,sz,_⟩ := a p d
  rw [eq] at rv sz
  refine ⟨r j,rv.trans (erase_subset ..),face_rise rv _ _,face_size _ sz,?_⟩
  intro y hy U _ sub m i iy
  obtain ⟨_,q,b,e,u⟩ := mem_filter.mp m
  have base := (a q b).2.2
  rw [e] at base
  have t := mem_powerset.mp (mem_filter.mp hy).1 iy
  by_contra n
  have v := base (mem_sdiff.mpr ⟨mem_of_mem_erase t,
    fun h => (mem_insert.mp h).elim (ne_of_mem_erase t) n⟩)
  exact (mem_sdiff.mp (u v)).2 (sub iy)

theorem hall_local {r : α → Finset α} (h : H ⊆ V.powerset) (st : Stable P H)
    (S : Finset ↥(RankMatching.holes V H)) (a : ∀ p ∈ S, Ready P r p) :
    #S ≤ #(S.biUnion choices) := by
  have b := LabelFlow.count (dual_closed V st.1) (records h st) (downward S) (active a)
    (dual_cube V H)
  unfold dual at b
  rw [sum_image (dual_inj h),sum_image (dual_inj h)] at b
  exact (lift h S).trans (b.trans (targets_le h S))

theorem selected {r : α → Finset α} (h : H ⊆ V.powerset) (st : Stable P H)
    (T : Finset ↥(RankMatching.holes V H)) (a : ∀ p ∈ T, Ready P r p) :
    ∃ f : ↥T → Cell α, Function.Injective f ∧ (∀ p, Fits p.val (f p)) ∧
      ∀ p, (direct p.val).1 ∈ H → f p = direct p.val := by
  have hall' (D : Finset ↥T) : #D ≤ #(D.biUnion fun p => choices p.val) := by
    have sub : D.image Subtype.val ⊆ T := by
      intro x hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact p.property
    have b := hall_local h st _ (fun p hp => a p (sub hp))
    rw [card_image_of_injective _ Subtype.val_injective] at b
    apply b.trans
    apply card_le_card
    intro z hz
    obtain ⟨p,hp,v⟩ := mem_biUnion.mp hz
    obtain ⟨q,t,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨q,t,v⟩
  obtain ⟨f,inj,t⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun p : ↥T => choices p.val)).mp hall'
  let K := T.attach.filter fun p => (direct p.val).1 ∈ H
  have allow (p) (x : p ∈ K) : Fits p.val (direct p.val) :=
    ⟨(mem_filter.mp x).2,subset_insert ..,mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss p.val⟩,
      mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss p.val⟩,fun _ _ _ v => v⟩
  obtain ⟨g,hg,ok,d⟩ := prescribe (r:=fun p : ↥T => Fits p.val) f inj
    (fun p => (fits _ _).mp (t p)) (fun p => direct p.val)
    ((distinct V H).comp Subtype.val_injective) K allow (fun p _ q => nested _ _)
  exact ⟨g,hg,ok,fun p v => d p (mem_filter.mpr ⟨mem_attach ..,v⟩)⟩

end Frankl.Labelled
