module

public import Frankl.WeightedMatch

/-!
# Fixing the pairs that are already edges

An occupied target (X,i) of the immediate extension X = Y ∪ {i}
must come from a subset of Y. Hence its former source may inherit
the previous destination of Y. We can fix every such edge in turn.
-/
@[expose] public section
namespace Frankl.RankMatching
open Finset LocalWeights StoppedFibre

section Exchange
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

def swapImage (f : ι → β) (a : ι) (b : β) (p : ι) :=
  if p = a then b else if f p = b then f a else f p

lemma swap_injective {f : ι → β} (inj : Function.Injective f) (a : ι) (b : β) :
    Function.Injective (swapImage f a b) := by
  intro p q e
  unfold swapImage at e
  have unique (x y) (t : f x = f y) : x = y := inj t
  split_ifs at e <;> grind

theorem prescribe {r : ι → β → Prop} (f : ι → β) (inj : Function.Injective f)
    (ok : ∀ a, r a (f a)) (d : ι → β) (distinct : Function.Injective d) (S : Finset ι)
    (allow : ∀ a ∈ S, r a (d a))
    (nested : ∀ a ∈ S, ∀ p, r p (d a) → ∀ q, r a q → r p q) :
    ∃ g : ι → β, Function.Injective g ∧ (∀ a, r a (g a)) ∧ ∀ a ∈ S, g a = d a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,inj,ok,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g,hg,t,u⟩ := ih (fun p hp => allow p (mem_insert_of_mem hp))
      (fun p hp => nested p (mem_insert_of_mem hp))
    refine ⟨swapImage g a (d a),swap_injective hg a _,?_,?_⟩
    · intro p
      by_cases e : p = a
      · subst p
        simpa [swapImage] using allow a (mem_insert_self ..)
      by_cases k : g p = d a
      · have h := nested a (mem_insert_self ..) p (k ▸ t p) (g a) (t a)
        simpa [swapImage,e,k] using h
      simpa [swapImage,e,k] using t p
    intro p hp
    rcases mem_insert.mp hp with rfl|v
    · simp [swapImage]
    have ne : p ≠ a := fun eq => ha (eq ▸ v)
    have nq : d p ≠ d a := distinct.ne ne
    simp [swapImage,ne,u p v,nq]

end Exchange

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α} {V : Finset α}

def direct (a : ↥(holes V H)) : Cell α := ⟨insert a.val.2 a.val.1,a.val.2⟩

lemma hole_miss (a : ↥(holes V H)) : a.val.2 ∉ a.val.1 :=
  (mem_sdiff.mp (mem_sigma.mp a.property).2).2

lemma recover (a : ↥(holes V H)) :
    (direct a).1.erase (direct a).2 = a.val.1 :=
  erase_insert (hole_miss a)

lemma distinct (V : Finset α) (H : CubeFamily α) :
    Function.Injective (direct (V:=V) (H:=H)) := by
  intro a b e
  have fst : a.val.1 = b.val.1 := by rw [← recover a,← recover b,e]
  have snd : a.val.2 = b.val.2 := congrArg Sigma.snd e
  exact Subtype.ext (Sigma.ext fst (heq_of_eq snd))

lemma earlier (a p : ↥(holes V H)) (hit : direct a ∈ options H p.val.1) :
    p.val.1 ⊆ a.val.1 := by
  obtain ⟨_,sub,i⟩ := (option_iff _).mp hit
  rw [← recover a]
  exact subset_erase.mpr ⟨sub,(mem_sdiff.mp i).2⟩

set_option maxHeartbeats 800000 in
theorem preserve (m : Match V H) :
    ∃ f : ↥(holes V H) → Cell α, Function.Injective f ∧
      (∀ a, (f a).1 ∈ H ∧ a.val.1 ⊆ (f a).1 ∧ (f a).2 ∈ (f a).1 \ a.val.1) ∧
      ∀ a, insert a.val.2 a.val.1 ∈ H → f a = direct a := by
  obtain ⟨g,inj,ok⟩ := m
  let S := (holes V H).attach.filter fun a => (direct a).1 ∈ H
  have allow (a) (u : a ∈ S) : direct a ∈ options H a.val.1 :=
    (option_iff _).mpr ⟨(mem_filter.mp u).2,subset_insert ..,
      mem_sdiff.mpr ⟨mem_insert_self ..,hole_miss a⟩⟩
  have nested (a) (_ : a ∈ S) (p : ↥(holes V H)) (u : direct a ∈ options H p.val.1)
      (q) (v : q ∈ options H a.val.1) : q ∈ options H p.val.1 := by
    obtain ⟨x,sub,i⟩ := (option_iff _).mp v
    have h := earlier a p u
    exact (option_iff _).mpr ⟨x,h.trans sub,sdiff_subset_sdiff_right _ h i⟩
  obtain ⟨f,hf,t,d⟩ := prescribe (r:=fun (a : ↥(holes V H)) (b : Cell α) => b ∈ options H a.val.1) g inj
    (fun a => (option_iff _).mpr (ok a)) direct (distinct V H) S allow nested
  exact ⟨f,hf,fun a => (option_iff _).mp (t a),
    fun a ha => d a (mem_filter.mpr ⟨mem_attach ..,ha⟩)⟩

theorem with_edges (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H) :
    ∃ f : ↥(holes V H) → Cell α, Function.Injective f ∧
      (∀ a, (f a).1 ∈ H ∧ a.val.1 ⊆ (f a).1 ∧ (f a).2 ∈ (f a).1 \ a.val.1) ∧
      ∀ a, insert a.val.2 a.val.1 ∈ H → f a = ⟨insert a.val.2 a.val.1,a.val.2⟩ :=
  preserve (exists_matching s h st)

end Frankl.RankMatching
