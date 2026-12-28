module

public import Frankl.MarkedArrow

/-!
# Both coordinates must be new

In the incidence matching the destination X contains the originally
requested j as well as the assigned i. Inside X every row containing j contains i.
We prove Hall's condition for this smaller graph using the selected labels of the complement family.
-/

@[expose] public section
namespace Frankl.Labelled
open Finset LocalWeights StoppedFibre StopEvents RankMatching LabelFlow

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α} {V Y X Z : Finset α}

def requests (S : Finset ↥(RankMatching.holes V H)) (Z : Finset α) :=
  Z.filter fun j => ∃ a ∈ S, a.val.2 = j ∧ a.val.1 ⊆ V \ Z

def choices (a : ↥(RankMatching.holes V H)) : Finset (Cell α) :=
  (options H a.val.1).filter fun b => a.val.2 ∈ b.1 ∧
    ∀ W ∈ H, W ⊆ b.1 → a.val.2 ∈ W → b.2 ∈ W

def Fits (a : ↥(RankMatching.holes V H)) (b : Cell α) : Prop :=
  b.1 ∈ H ∧ a.val.1 ⊆ b.1 ∧ b.2 ∈ b.1 \ a.val.1 ∧ a.val.2 ∈ b.1 \ a.val.1 ∧
    ∀ W ∈ H, W ⊆ b.1 → a.val.2 ∈ W → b.2 ∈ W

lemma fits (a : ↥(RankMatching.holes V H)) (b : Cell α) : b ∈ choices a ↔ Fits a b := by
  rw [choices,mem_filter,option_iff,Fits,mem_sdiff,mem_sdiff]
  have := hole_miss a
  tauto

lemma downward (S : Finset ↥(RankMatching.holes V H)) : Marks (dual V H) (requests S) := by
  refine ⟨fun _ _ => filter_subset _ _,?_⟩
  intro X _ Z _ u j m
  obtain ⟨p,q⟩ := mem_inter.mp m
  obtain ⟨_,a,s,e,t⟩ := mem_filter.mp q
  exact mem_filter.mpr ⟨p,a,s,e,t.trans (sdiff_subset_sdiff_right V u)⟩

lemma lift (h : H ⊆ V.powerset) (S : Finset ↥(RankMatching.holes V H)) :
    #S ≤ ∑ X ∈ H, #(requests S (V \ X)) := by
  let T : Finset (Cell α) := H.sigma fun X => requests S (V \ X)
  suffices #S ≤ #T by simpa only [T,card_sigma] using this
  refine card_le_card_of_injOn Subtype.val ?_ (Set.injOn_of_injective Subtype.val_injective)
  intro a s
  obtain ⟨x,t⟩ := mem_sigma.mp a.property
  exact mem_sigma.mpr ⟨x,mem_filter.mpr ⟨t,a,s,rfl,
    by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h x))]⟩⟩

lemma reverse_sub (h : H ⊆ V.powerset) (x : X ∈ H) (y : Y ∈ H)
    (u : V \ X ⊆ V \ Y) : Y ⊆ X := by
  have t := sdiff_subset_sdiff_right V u
  rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h x)),
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h y))] at t

lemma reach (h : H ⊆ V.powerset) (S : Finset ↥(RankMatching.holes V H)) (x : X ∈ H) {i : α}
    (t : i ∈ supply V (dual V H) (requests S) (V \ X)) :
    (⟨X,i⟩ : Cell α) ∈ S.biUnion choices := by
  obtain ⟨a,Z,z,u,n⟩ := mem_filter.mp t
  obtain ⟨Y,y,rfl⟩ := mem_image.mp z
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h x))] at a
  obtain ⟨iv,rev⟩ := insert_subset_iff.mp (mem_gens.mp u).1
  have yx := reverse_sub h x y rev
  obtain ⟨j,b,c⟩ := Finset.not_subset.mp n
  obtain ⟨jv,p,q,e,r⟩ := mem_filter.mp b
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h y))] at r
  have jx : j ∈ X := by
    by_contra k
    exact c (mem_sdiff.mpr ⟨(mem_sdiff.mp jv).1,k⟩)
  have dep (W) (w : W ∈ H) (sub : W ⊆ X) (pj : p.val.2 ∈ W) : i ∈ W := by
    by_contra miss
    have sw : insert i (V \ X) ⊆ V \ W := insert_subset_iff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp iv).1,miss⟩,sdiff_subset_sdiff_right _ sub⟩
    have le := (mem_gens.mp u).2 _ (mem_image_of_mem _ w) sw
    exact (mem_sdiff.mp jv).2 (reverse_sub h y w le (e ▸ pj))
  exact mem_biUnion.mpr ⟨p,q,(fits _ _).mpr ⟨x,r.trans yx,
    mem_sdiff.mpr ⟨a,fun v => (mem_sdiff.mp iv).2 (r v)⟩,
    mem_sdiff.mpr ⟨e.symm ▸ jx,hole_miss p⟩,dep⟩⟩

lemma targets_le (h : H ⊆ V.powerset) (S : Finset ↥(RankMatching.holes V H)) :
    (∑ X ∈ H, #(supply V (dual V H) (requests S) (V \ X))) ≤ #(S.biUnion choices) := by
  let T : Finset (Cell α) := H.sigma fun X => supply V (dual V H) (requests S) (V \ X)
  have sub : T ⊆ S.biUnion choices := by
    rintro ⟨X,i⟩ t
    obtain ⟨x,b⟩ := mem_sigma.mp t
    exact reach h S x b
  simpa only [T,card_sigma] using card_le_card sub

theorem hall (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H)
    (S : Finset ↥(RankMatching.holes V H)) : #S ≤ #(S.biUnion choices) := by
  have b := LabelFlow.count (dual_closed V st.1) (records h st) (downward S) (active_of_small (small s H) _ _)
    (dual_cube V H)
  unfold dual at b
  rw [sum_image (dual_inj h),sum_image (dual_inj h)] at b
  exact (lift h S).trans (b.trans (targets_le h S))

theorem matching (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H) :
    ∃ f : ↥(RankMatching.holes V H) → Cell α, Function.Injective f ∧ ∀ a, Fits a (f a) := by
  obtain ⟨f,inj,t⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp (hall s h st)
  exact ⟨f,inj,fun a => (fits a _).mp (t a)⟩

lemma nested (a p : ↥(RankMatching.holes V H)) (u : Fits p (direct a))
    (q : Cell α) (v : Fits a q) : Fits p q := by
  obtain ⟨x,sub,i,j,dep⟩ := u
  obtain ⟨y,t,k,l,dep'⟩ := v
  have r := earlier a p ((option_iff _).mpr ⟨x,sub,i⟩)
  have e : (direct a).1 ⊆ q.1 := insert_subset_iff.mpr ⟨(mem_sdiff.mp l).1,t⟩
  have same : p.val.2 = a.val.2 := by
    rcases mem_insert.mp (mem_sdiff.mp j).1 with eq|u
    · exact eq
    exact (hole_miss a (dep _ (mem_sigma.mp a.property).1 (subset_insert ..) u)).elim
  refine ⟨y,r.trans t,sdiff_subset_sdiff_right _ r k,sdiff_subset_sdiff_left _ e j,?_⟩
  rw [same]
  exact dep'

/-- Both labels are in the difference, and all one-step edges are fixed. -/
theorem with_edges (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H) :
    ∃ f : ↥(RankMatching.holes V H) → Cell α, Function.Injective f ∧
      (∀ a, (f a).1 ∈ H ∧ a.val.1 ⊆ (f a).1 ∧
        (f a).2 ∈ (f a).1 \ a.val.1 ∧ a.val.2 ∈ (f a).1 \ a.val.1 ∧
        ∀ W ∈ H, W ⊆ (f a).1 → a.val.2 ∈ W → (f a).2 ∈ W) ∧
      ∀ a, insert a.val.2 a.val.1 ∈ H → f a = ⟨insert a.val.2 a.val.1,a.val.2⟩ := by
  obtain ⟨f,inj,t⟩ := matching s h st
  let S := (RankMatching.holes V H).attach.filter fun a => (direct a).1 ∈ H
  have allow (a) (u : a ∈ S) : Fits a (direct a) :=
    ⟨(mem_filter.mp u).2,subset_insert ..,mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss a⟩,
      mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss a⟩,fun _ _ _ v => v⟩
  obtain ⟨g,hg,ok,d⟩ := prescribe (r:=Fits) f inj t direct (distinct V H) S allow
    (fun a _ p => nested a p)
  exact ⟨g,hg,ok,fun a ha => d a (mem_filter.mpr ⟨mem_attach ..,ha⟩)⟩

end Frankl.Labelled
