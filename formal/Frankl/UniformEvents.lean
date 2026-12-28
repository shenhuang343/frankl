module

public import Frankl.TraceFC

/-!
# Restricted tests after all completions on a new block
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {s : ℕ}

def short (s : ℕ) (W : Finset α) := W.powerset.filter (fun Y => #(W \ Y) < s)

def enough (s : ℕ) (W : Finset α) := W.powerset.filter (fun Y => ¬#(W \ Y) < s)

lemma short_fit : short s W ⊆ W.powerset := filter_subset ..

lemma enough_fit : enough s W ⊆ W.powerset := filter_subset ..

lemma parts (s : ℕ) (W : Finset α) : #(short s W) + #(enough s W) = 2^#W := by
  rw [short,enough,card_filter_add_card_filter_not,card_powerset]

lemma split_row (h : Z ⊆ V ∪ W) : Z ∩ V ∪ Z ∩ W = Z := by
  rw [← inter_union_distrib_left,inter_eq_left.mpr h]

lemma event_mem :
    X ∈ event V P i ↔ X ⊆ V ∧ i ∉ X ∧ ¬ ∃ A ∈ P, i ∈ A ∧ Disjoint X A := by
  simp only [event,avoid,mem_filter,mem_powerset,subset_erase,union_empty,and_assoc]

omit [DecidableEq α] in
lemma paddings : powersetCard s W ⊆ W.powerset :=
  fun _ a => mem_powerset.mpr (mem_powersetCard.mp a).1

lemma padded_event (h : i ∈ V) (d : Disjoint V W) (p : P ⊆ V.powerset) (s : ℕ)
    (x : X ⊆ V) (y : Y ⊆ W) :
    X ∪ Y ∈ event (V ∪ W) (box P (powersetCard s W)) i ↔
      i ∉ X ∧ (#(W \ Y) < s ∨ X ∈ event V P i) := by
  have e (Z : Finset α) (z : Z ⊆ W) : i ∉ Z := fun j => disjoint_left.mp d h (z j)
  rw [event_mem]
  constructor
  · rintro ⟨_,k,l⟩
    have u : i ∉ X := fun v => k (mem_union_left _ v)
    refine ⟨u,or_iff_not_imp_left.mpr fun v => event_mem.mpr ⟨x,u,?_⟩⟩
    rintro ⟨T,t,g,r⟩
    obtain ⟨B,b,m⟩ := exists_subset_card_eq (le_of_not_gt v)
    have z := b.trans (sdiff_subset : W \ Y ⊆ W)
    refine l ⟨_,box_intro t (mem_powersetCard.mpr ⟨z,m⟩),mem_union_left _ g,?_⟩
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨r,d.mono x z⟩,d.symm.mono y (mem_powerset.mp (p t)),
      disjoint_left.mpr fun _ a c => (mem_sdiff.mp (b c)).2 a⟩
  rintro ⟨k,l⟩
  refine ⟨union_subset_union x y,fun v => (mem_union.mp v).elim k (e _ y),?_⟩
  rintro ⟨T,t,g,r⟩
  obtain ⟨A,a,B,b,rfl⟩ := box_elim t
  obtain ⟨z,m⟩ := mem_powersetCard.mp b
  have f : i ∈ A := (mem_union.mp g).resolve_right (e _ z)
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at r
  rcases l with j|j
  · have c : B ⊆ W \ Y := fun _ v =>
      mem_sdiff.mpr ⟨z v,fun a => disjoint_left.mp r.2.2 a v⟩
    exact j.not_ge (m ▸ card_le_card c : s ≤ #(W \ Y))
  exact (event_mem.mp j).2.2 ⟨A,a,f,r.1.1⟩

lemma paired (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (x : X ⊆ V) (y : Y ⊆ W) : X ∪ Y ∈ box A B ↔ X ∈ A ∧ Y ∈ B := by
  refine ⟨fun m => ?_,fun k => box_intro k.1 k.2⟩
  obtain ⟨T,t,L,l,g⟩ := box_elim m
  have e : (T,L) = (X,Y) := box_inj d (Subset.rfl : V.powerset ⊆ V.powerset) Subset.rfl
    (mem_product.mpr ⟨a t,b l⟩)
    (mem_product.mpr ⟨mem_powerset.mpr x,mem_powerset.mpr y⟩) g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨t,l⟩


theorem event_split (h : i ∈ V) (d : Disjoint V W) (p : P ⊆ V.powerset) (s : ℕ) :
    event (V ∪ W) (box P (powersetCard s W)) i =
      box (V.erase i).powerset (short s W) ∪ box (event V P i) (enough s W) := by
  have f : (V.erase i).powerset ⊆ V.powerset := powerset_mono.mpr (erase_subset ..)
  ext Z
  by_cases z : Z ⊆ V ∪ W
  · have a := inter_subset_right (s₁:=Z) (s₂:=V)
    have b := inter_subset_right (s₁:=Z) (s₂:=W)
    rw [← split_row z,mem_union,padded_event h d p s a b,paired d f short_fit a b,
      paired d (event_fit h P) enough_fit a b]
    simp only [mem_powerset,subset_erase,a,short,enough,mem_filter,b,true_and,event_mem]
    tauto
  exact iff_of_false (fun k => z (event_mem.mp k).1) (fun k =>
    z (mem_powerset.mp ((union_subset (box_fit f short_fit)
      (box_fit (event_fit h P) enough_fit)) k)))

lemma split_disjoint (h : i ∈ V) (d : Disjoint V W) (P : CubeFamily α) (s : ℕ) :
    Disjoint (box (V.erase i).powerset (short s W)) (box (event V P i) (enough s W)) := by
  refine disjoint_left.mpr fun Z z u => ?_
  obtain ⟨A,a,B,b,rfl⟩ := box_elim z
  have g := ((paired d (event_fit h P) enough_fit
    ((mem_powerset.mp a).trans (erase_subset ..)) (mem_powerset.mp (short_fit b))).mp u).2
  exact (mem_filter.mp g).2 (mem_filter.mp b).2

end Frankl.Restricted
