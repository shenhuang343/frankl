module

public import Frankl.Pairing
public import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-!
# An upper bound for omissions in one direction

Apply the Harris–Kleitman inequality to two downsets. Both endpoints
of an internal edge in the omitted direction remain in the same level.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A H L U : CubeFamily α}
variable {I X y : Finset α} {q : α} {r : ℕ}

def level (A : CubeFamily α) (r : ℕ) :=
  (A.filter fun X => #(gens A X) ≤ r).biUnion (gens A)

def omittedAt (A : CubeFamily α) (r : ℕ) (q : α) :=
  (A.filter fun X => #(gens A X) ≤ r ∧ q ∈ X).biUnion (fun X => holes A X q)

theorem mem_level :
    y ∈ level A r ↔ ∃ X ∈ A, #(gens A X) ≤ r ∧ y ∈ gens A X := by
  simp only [level,mem_biUnion,mem_filter,and_assoc]

theorem level_ideal (h : Closed A) (box : ∀ X ∈ A, X ⊆ I) (r : ℕ) :
    IsIdeal I (level A r) := by
  intro y hy
  obtain ⟨X,hx,le,mem⟩ := mem_level.mp hy
  have sub := (mem_gens.mp mem).1
  refine ⟨sub.trans (box X hx),?_⟩
  intro z hz
  obtain ⟨Y,hY,g⟩ := h.gen_exists ⟨X,hx,hz.trans sub⟩
  have inc := (mem_gens.mp g).2 X hx (hz.trans sub)
  exact mem_level.mpr ⟨Y,hY,(gen_mono A inc).trans le,g⟩

/-- An omission gives two points in H outside the downset L. -/
theorem two_points (h : IsIdeal I H) (l : IsIdeal I L)
    (zero : ∀ y ∈ U, q ∉ y) (dis : ∀ y ∈ U, y ∉ L)
    (one : ∀ y ∈ U, insert q y ∈ H) :
    2 * #U * 2^#I + #H * #L ≤ #H * 2^#I := by
  have ha : IsLowerSet (H : Set (Finset α)) :=
    fun _ _ sub hy => (h _ hy).2 _ sub
  have la : IsLowerSet (L : Set (Finset α)) :=
    fun _ _ sub hy => (l _ hy).2 _ sub
  have corr := ha.le_card_inter_finset' la (s:=I)
    (fun X hx => (h X hx).1) (fun X hx => (l X hx).1)
  have inj : Set.InjOn (insert q) (↑U : Set (Finset α)) := by
    intro y hy z hz e
    have eq := congrArg (fun x : Finset α => x.erase q) e
    simpa only [erase_insert (zero _ hy),erase_insert (zero _ hz)] using eq
  have gap : Disjoint U (U.image (insert q)) := by
    apply disjoint_left.mpr
    intro z hz mem
    obtain ⟨y,_,rfl⟩ := mem_image.mp mem
    exact zero _ hz (mem_insert_self ..)
  have sub : U ∪ U.image (insert q) ⊆ H \ L := by
    intro z hz
    rcases mem_union.mp hz with a|a
    · exact mem_sdiff.mpr ⟨(h _ (one z a)).2 z (subset_insert ..),dis z a⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp a
    exact mem_sdiff.mpr ⟨one _ hy,fun mem => dis _ hy ((l _ mem).2 _ (subset_insert ..))⟩
  have ca := card_le_card sub
  rw [card_union_of_disjoint gap,card_image_of_injOn inj,← two_mul] at ca
  have eq := card_sdiff_add_card_inter H L
  have p := Nat.mul_le_mul_right (2^#I) (Nat.add_le_add_right ca #(H ∩ L))
  rw [eq,add_mul] at p
  rw [Nat.mul_comm _ #(H ∩ L)] at corr
  exact (Nat.add_le_add_left corr _).trans p

theorem omitted_bound (h : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (l : IsIdeal I L) (force : ∀ y ∈ omittedAt A r q, y ∉ L) :
    2 * #(omittedAt A r q) * 2^#I + #(level A r) * #L ≤ #(level A r) * 2^#I := by
  apply two_points (q:=q) (level_ideal h box r) l _ force
  · intro y hy
    obtain ⟨X,hx,g⟩ := mem_biUnion.mp hy
    obtain ⟨ax,le,mem⟩ := mem_filter.mp hx
    obtain ⟨sub,minimal⟩ := mem_gens.mp (mem_filter.mp g).1
    exact mem_level.mpr ⟨X,ax,le,mem_gens.mpr ⟨insert_subset_iff.mpr ⟨mem,sub⟩,
      fun W hw w => minimal _ hw ((subset_insert _ _).trans w)⟩⟩
  · intro y hy
    obtain ⟨X,_,g⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp g).2

end Frankl
