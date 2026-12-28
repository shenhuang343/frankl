module

public import Frankl.Transversal
public import Frankl.SixEdges
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# A union-stable class over a rare block

Within a union-closed family R, every point of S occurs at most c times.
A small transversal of its nonempty traces bounds how often R can meet S.
Apply the four functions theorem to the rows avoiding S and a second
family whose members contain S, have fixed exterior, and act on R by union.
-/
@[expose] public section
namespace Frankl.RareBlock
open Finset LocalWeights WeakBias Transversal
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α] {R A : Finset (Finset α)}
  {L S T : Finset α} {c k : ℕ}

def allOf (R : Finset (Finset α)) (S : Finset α) := R.filter (S ⊆ ·)
def noneOf (R : Finset (Finset α)) (S : Finset α) := R.filter (Disjoint · S)

lemma trace_closed (h : Joined R) (S : Finset α) : Joined (traces R S) := by
  intro X hx Y hy
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨B ∪ C,h _ hb _ hc,union_inter_distrib_right ..⟩

lemma trace_cap (R S : Finset (Finset α)) (U : Finset α) (x : α) (hs : R ⊆ S) :
    degree (traces R U) x ≤ degree S x := by
  unfold traces degree
  rw [filter_image]
  refine card_image_le.trans (card_le_card ?_)
  intro X hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs a,(mem_inter.mp b).1⟩

/-- Large transversals force a point of high absolute frequency. -/
theorem short_cover (hr : Joined R) (cap : ∀ x ∈ S, degree R x ≤ c)
    (small : c < 2^k) : ∃ T ⊆ S, Cover (traces R S) T ∧ #T ≤ k := by
  have sub : traces R S ⊆ S.powerset := by
    intro X hx
    obtain ⟨B,_,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr inter_subset_right
  obtain ⟨T,st,ht⟩ := choose_least sub
  refine ⟨T,st,ht.1,?_⟩
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #T by omega)
  obtain ⟨w,hw⟩ := witnesses ht
  have count := containing (trace_closed hr S) hw x
  have freq := (trace_cap R R S x (Subset.refl _)).trans (cap x (st hx))
  unfold degree at freq
  have used : x ∈ {i ∈ T | x ∈ w i} := mem_filter.mpr ⟨hx,(hw _ hx).2.1⟩
  have pos := card_pos.mpr ⟨x,used⟩
  have parts := card_filter_add_card_filter_not (s := T) (fun i => x ∈ w i)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : #{i ∈ T | x ∉ w i} ≤ #T - 1)
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ #T - 1)
  have e : 2^#T = 2^(#T-1)*2 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ #T by omega)] using
      (pow_succ (2 : ℕ) (#T-1))
  omega

lemma inside_cap (cap : ∀ x ∈ S, degree R x ≤ c) (ne : S.Nonempty) :
    #(allOf R S) ≤ c := by
  obtain ⟨x,hx⟩ := ne
  refine le_trans (card_le_card ?_) (cap x hx)
  intro X hX
  obtain ⟨r,s⟩ := mem_filter.mp hX
  exact mem_filter.mpr ⟨r,s hx⟩

/-- Remove the full traces before counting hits on the transversal. -/
theorem avoidance (cap : ∀ x ∈ S, degree R x ≤ c) (st : T ⊆ S)
    (hit : Cover (traces R S) T) :
    #R ≤ #(noneOf R S) + #(allOf R S) + #T * (c - #(allOf R S)) := by
  let E := fun x => {X ∈ R | x ∈ X} \ allOf R S
  have sub : R ⊆ (noneOf R S ∪ allOf R S) ∪ T.biUnion E := by
    intro X hx
    by_cases d : Disjoint X S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,d⟩))
    by_cases f : X ∈ allOf R S
    · exact mem_union_left _ (mem_union_right _ f)
    have ne : X ∩ S ≠ ∅ := fun e => d (disjoint_iff_inter_eq_empty.mpr e)
    obtain ⟨x,hx',ht⟩ := hit _ (mem_image_of_mem (fun B => B ∩ S) hx) ne
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,ht,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hx,(mem_inter.mp hx').1⟩,f⟩⟩)
  have one (x) (hx : x ∈ T) : #(E x) ≤ c - #(allOf R S) := by
    have u : allOf R S ⊆ {X ∈ R | x ∈ X} :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2 (st hx)⟩
    rw [show E x = _ from rfl,card_sdiff_of_subset u]
    exact Nat.sub_le_sub_right (cap x (st hx)) _
  have s := sum_le_sum one
  rw [sum_const,smul_eq_mul] at s
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (card_biUnion_le.trans s)))

theorem daykin (block : ∀ X ∈ A, S ⊆ X ∧ X ⊆ S ∪ L)
    (act : ∀ X ∈ R, ∀ Y ∈ A, X ∪ Y ∈ R) :
    #(noneOf R S) * #A ≤ 2^#L * #(allOf R S) := by
  have inf : noneOf R S ⊼ A ⊆ L.powerset := by
    intro Z hz
    obtain ⟨X,hx,Y,hy,rfl⟩ := mem_infs.mp hz
    refine mem_powerset.mpr ?_
    intro x h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact (mem_union.mp ((block _ hy).2 b)).resolve_left
      (disjoint_left.mp (mem_filter.mp hx).2 a)
  have sup : noneOf R S ⊻ A ⊆ allOf R S := by
    intro Z hz
    obtain ⟨X,hx,Y,hy,rfl⟩ := mem_sups.mp hz
    exact mem_filter.mpr ⟨act _ (mem_filter.mp hx).1 _ hy,
      (block _ hy).1.trans subset_union_right⟩
  rw [← card_powerset]
  exact (le_card_infs_mul_card_sups _ _).trans
    (Nat.mul_le_mul (card_le_card inf) (card_le_card sup))

/-- This arithmetic form keeps the overlap correction for the full rows. -/
lemma ratio {u r h t : ℕ} (cover : u ≤ r + h + t*(c-h)) (lim : t ≤ k)
    (hc : h ≤ c) (sparse : k*c ≤ u) (base : c ≤ u) :
    (u-c)*h ≤ r*c := by
  have ck : t*c ≤ u := (Nat.mul_le_mul_right c lim).trans sparse
  have d : (u-c)*h + c*h = u*h := by rw [← add_mul,Nat.sub_add_cancel base]
  have e : (u-t*c)*(c-h) + t*c*(c-h) = u*(c-h) := by
    rw [← add_mul,Nat.sub_add_cancel ck]
  have f : u*(c-h) + u*h = u*c := by rw [← mul_add,Nat.sub_add_cancel hc]
  have g := Nat.mul_le_mul_right c cover
  nlinarith [Nat.zero_le ((u-t*c)*(c-h))]

/-- Union action over a block with k*c at most the size of R.
    A nonempty full fibre is enough, with no restriction on |S|. -/
theorem capacity (hr : Joined R) (ne : S.Nonempty)
    (cap : ∀ x ∈ S, degree R x ≤ c) (small : c < 2^k)
    (sparse : k*c ≤ #R) (pos : (allOf R S).Nonempty)
    (block : ∀ X ∈ A, S ⊆ X ∧ X ⊆ S ∪ L)
    (act : ∀ X ∈ R, ∀ Y ∈ A, X ∪ Y ∈ R) :
    (#R-c)*#A ≤ 2^#L*c := by
  obtain ⟨T,st,hit,lim⟩ := short_cover hr cap small
  have hc := inside_cap cap ne
  have hpos := card_pos.mpr pos
  have hk : 1 ≤ k := by
    by_contra! neg
    rw [show k = 0 by omega,pow_zero] at small
    omega
  have base : c ≤ #R := le_trans (by simpa using Nat.mul_le_mul_right c hk) sparse
  have d := ratio (avoidance cap st hit) lim hc sparse base
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = ((#R-c)*#(allOf R S))*#A := by ring
    _ ≤ (#(noneOf R S)*c)*#A := Nat.mul_le_mul_right _ d
    _ = (#(noneOf R S)*#A)*c := by ring
    _ ≤ (2^#L*#(allOf R S))*c := Nat.mul_le_mul_right _ (daykin block act)
    _ = _ := by ring

end Frankl.RareBlock
