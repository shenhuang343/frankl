module

public import Frankl.LocalLabels

/-!
# Adding every existing edge and counting the missed labels

Direct requests may be included for every coordinate, even those
whose face condition fails. A target with its lower face present
can serve only a request of that very label.
-/
@[expose] public section
namespace Frankl.Labelled
open Finset LocalWeights RankMatching

variable {α : Type*} [DecidableEq α] {H P : CubeFamily α} {V : Finset α}
variable {r : α → Finset α}

def CanAsk (P : CubeFamily α) (r : α → Finset α) (a : ↥(RankMatching.holes V H)) :=
  Ready P r a ∨ (direct a).1 ∈ H

lemma own_label {a p : ↥(RankMatching.holes V H)} (u : Fits p (direct a)) :
    p.val.2 = a.val.2 := by
  rcases mem_insert.mp (mem_sdiff.mp u.2.2.2.1).1 with eq|v
  · exact eq
  exact (hole_miss a (u.2.2.2.2 _ (mem_sigma.mp a.property).1 (subset_insert ..) v)).elim

lemma direct_ready {a p : ↥(RankMatching.holes V H)} (u : Fits p (direct a))
    (t : Ready P r p) : Ready P r a := by
  have le := earlier a p ((option_iff _).mpr ⟨u.1,u.2.1,u.2.2.1⟩)
  obtain ⟨rv,sz,b⟩ := t
  rw [own_label u] at rv sz b
  exact ⟨rv,sz,b.trans le⟩

lemma diagonal {p : ↥(RankMatching.holes V H)} (u : (direct p).1 ∈ H) :
    Fits p (direct p) :=
  ⟨u,subset_insert ..,mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss p⟩,
    mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss p⟩,fun _ _ _ v => v⟩

theorem hall_extended (h : H ⊆ V.powerset) (st : Stable P H)
    (S : Finset ↥(RankMatching.holes V H)) (a : ∀ p ∈ S, CanAsk P r p) :
    #S ≤ #(S.biUnion choices) := by
  classical
  let A := S.filter (Ready P r)
  let B := S.filter (fun p => ¬ Ready P r p)
  have ok (p) (v : p ∈ A) : Ready P r p := (mem_filter.mp v).2
  have free : Disjoint (A.biUnion choices) (B.image direct) := by
    apply disjoint_left.mpr
    intro b x y
    obtain ⟨p,v,t⟩ := mem_biUnion.mp x
    obtain ⟨q,w,rfl⟩ := mem_image.mp y
    exact (mem_filter.mp w).2 (direct_ready ((fits _ _).mp t) (ok p v))
  have sub : A.biUnion choices ∪ B.image direct ⊆ S.biUnion choices := by
    intro b x
    rcases mem_union.mp x with u|v
    · obtain ⟨p,y,z⟩ := mem_biUnion.mp u
      exact mem_biUnion.mpr ⟨p,(mem_filter.mp y).1,z⟩
    obtain ⟨p,y,rfl⟩ := mem_image.mp v
    obtain ⟨v,n⟩ := mem_filter.mp y
    exact mem_biUnion.mpr ⟨p,v,(fits p _).mpr (diagonal ((a p v).resolve_left n))⟩
  have m := card_le_card sub
  rw [card_union_of_disjoint free,card_image_of_injective _ (distinct V H)] at m
  have eq : #A + #B = #S := card_filter_add_card_filter_not (Ready P r)
  exact eq.ge.trans ((Nat.add_le_add (hall_local h st A ok) (le_refl #B)).trans m)

theorem assign (h : H ⊆ V.powerset) (st : Stable P H)
    (T : Finset ↥(RankMatching.holes V H)) (a : ∀ p ∈ T, CanAsk P r p) :
    ∃ f : ↥T → Cell α, Function.Injective f ∧ (∀ p, Fits p.val (f p)) ∧
      ∀ p, (direct p.val).1 ∈ H → f p = direct p.val := by
  have hall' (D : Finset ↥T) : #D ≤ #(D.biUnion fun p => choices p.val) := by
    have sub : D.image Subtype.val ⊆ T := by
      intro x hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact p.property
    have b := hall_extended h st _ (fun p hp => a p (sub hp))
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
  have allow (p) (x : p ∈ K) : Fits p.val (direct p.val) := diagonal (mem_filter.mp x).2
  obtain ⟨g,hg,ok,d⟩ := prescribe (r:=fun p : ↥T => Fits p.val) f inj
    (fun p => (fits _ _).mp (t p)) (fun p => direct p.val)
    ((distinct V H).comp Subtype.val_injective) K allow (fun p _ q => nested _ _)
  exact ⟨g,hg,ok,fun p v => d p (mem_filter.mpr ⟨mem_attach ..,v⟩)⟩

/-- If every nonedge has an admissible base for its label, all holes match. -/
theorem full (h : H ⊆ V.powerset) (st : Stable P H)
    (a : ∀ p : ↥(RankMatching.holes V H), (direct p).1 ∉ H → Ready P r p) :
    ∃ f : ↥(RankMatching.holes V H) → Cell α, Function.Injective f ∧
      (∀ p, Fits p (f p)) ∧ ∀ p, (direct p).1 ∈ H → f p = direct p := by
  have ask (p : ↥(RankMatching.holes V H)) : CanAsk P r p := by
    by_cases b : (direct p).1 ∈ H
    · exact Or.inr b
    exact Or.inl (a p b)
  obtain ⟨f,inj,t⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp
    (fun S => hall_extended h st S (fun p _ => ask p))
  let K := (RankMatching.holes V H).attach.filter fun p => (direct p).1 ∈ H
  have allow (p) (x : p ∈ K) : Fits p (direct p) := diagonal (mem_filter.mp x).2
  obtain ⟨g,hg,ok,d⟩ := prescribe (r:=Fits) f inj (fun p => (fits _ _).mp (t p))
    direct (distinct V H) K allow (fun p _ q => nested p q)
  exact ⟨g,hg,ok,fun p v => d p (mem_filter.mpr ⟨mem_attach ..,v⟩)⟩

theorem criteria (h : H ⊆ V.powerset) (st : Stable P H)
    (a : ∀ p : ↥(RankMatching.holes V H), (direct p).1 ∉ H → Ready P r p) :
    Tests V H := by
  obtain ⟨f,inj,ok,_⟩ := full h st a
  exact necessary h ⟨f,inj,fun p => ⟨(ok p).1,(ok p).2.1,(ok p).2.2.1⟩⟩

end Frankl.Labelled
