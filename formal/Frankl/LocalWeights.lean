module

public import Frankl.ZeroTrace
public import Mathlib.Data.Finset.Powerset

/-!
# Local weights in a union-closed family

A pattern forces a frequent element if every group of rows with a
common outside part has nonnegative total charge. It suffices to test
the closures of sets of negative rows. The numerical search is separate.
-/

@[expose] public section
namespace Frankl.LocalWeights
open Finset

variable {α : Type*} [DecidableEq α]
  {F P H N : Finset (Finset α)} {S X Z : Finset α} {w : α → ℤ}

def Joined (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F

def Stable (P H : Finset (Finset α)) : Prop :=
  Joined H ∧ ∀ x ∈ H, ∀ y ∈ P, x ∪ y ∈ H

def fibre (F : Finset (Finset α)) (S Z : Finset α) :=
  (F.filter (fun x => x \ S = Z)).image (fun x => x ∩ S)

lemma mem_fibre : X ∈ fibre F S Z ↔ ∃ x ∈ F, x \ S = Z ∧ x ∩ S = X := by
  simp [fibre, and_assoc]

lemma fibre_internal : fibre F S Z ⊆ S.powerset := by
  intro X hx
  obtain ⟨x,_,_,rfl⟩ := mem_fibre.mp hx
  exact mem_powerset.mpr inter_subset_right

lemma fibre_stable (hF : Joined F) (hP : P ⊆ F) (hin : P ⊆ S.powerset) :
    Stable P (fibre F S Z) := by
  constructor
  · intro X hx Y hy
    obtain ⟨x,hf,ex,rfl⟩ := mem_fibre.mp hx
    obtain ⟨y,hg,ey,rfl⟩ := mem_fibre.mp hy
    refine mem_fibre.mpr ⟨_, hF x hf y hg, ?_, union_inter_distrib_right ..⟩
    rw [union_sdiff_distrib, ex, ey, union_self]
  · intro X hx y hy
    obtain ⟨x,hf,ex,rfl⟩ := mem_fibre.mp hx
    have sub := mem_powerset.mp (hin hy)
    refine mem_fibre.mpr ⟨_, hF x hf y (hP hy), ?_, ?_⟩
    · rw [union_sdiff_distrib, ex, sdiff_eq_empty_iff_subset.mpr sub, union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr sub]

lemma fibres_sum (F : Finset (Finset α)) (S : Finset α) (g : Finset α → ℤ) :
    ∑ Z ∈ F.image (fun x => x \ S), ∑ X ∈ fibre F S Z, g X =
      ∑ x ∈ F, g (x ∩ S) := by
  have split := sum_fiberwise_of_maps_to
    (s := F) (t := F.image fun x => x \ S) (g := fun x => x \ S)
    (fun x hx => mem_image_of_mem _ hx) (fun x => g (x ∩ S))
  refine Eq.trans ?_ split
  apply sum_congr rfl
  intro Z _
  unfold fibre
  refine sum_image ?_
  intro x hx y hy eq
  change x ∩ S = y ∩ S at eq
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  calc
    x = x \ S ∪ x ∩ S := (sdiff_union_inter x S).symm
    _ = y \ S ∪ y ∩ S := by rw [a, b, eq]
    _ = y := sdiff_union_inter y S

def charge (S : Finset α) (w : α → ℤ) (X : Finset α) :=
  ∑ i ∈ S, w i * (2 * (if i ∈ X then 1 else 0) - 1)

lemma charge_sum (F : Finset (Finset α)) (S : Finset α) (w : α → ℤ) :
    ∑ x ∈ F, charge S w (x ∩ S) =
    ∑ i ∈ S, w i * (2 * (#(F.filter fun x => i ∈ x) : ℤ) - #F) := by
  unfold charge
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_inter, hi, and_true, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one, sum_boole]

theorem frequent (hF : Joined F) (hP : P ⊆ F) (hin : P ⊆ S.powerset)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : ∃ i ∈ S, 0 < w i)
    (test : ∀ H ⊆ S.powerset, Stable P H → 0 ≤ ∑ x ∈ H, charge S w x) :
    ∃ i ∈ S, #F ≤ 2 * #(F.filter fun x => i ∈ x) := by
  by_contra! h
  have good : 0 ≤ ∑ x ∈ F, charge S w (x ∩ S) := by
    rw [← fibres_sum F S (charge S w)]
    exact sum_nonneg fun Z _ => test _ fibre_internal (fibre_stable hF hP hin)
  rw [charge_sum] at good
  have neg (i) (hi : i ∈ S) : 2 * (#(F.filter fun x => i ∈ x) : ℤ) - #F < 0 := by
    have := h i hi
    omega
  obtain ⟨j,hj,p⟩ := hp
  refine not_lt_of_ge good ?_
  rw [← sum_const_zero (s := S) (M := ℤ)]
  exact sum_lt_sum (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (neg i hi).le)
    ⟨j,hj,mul_neg_of_pos_of_neg p (neg j hj)⟩


/-- Least stable family containing a specified set of rows. -/
def Generated (P N H : Finset (Finset α)) : Prop :=
  Stable P H ∧ N ⊆ H ∧ ∀ G, Stable P G → N ⊆ G → H ⊆ G

lemma generated_empty (P : Finset (Finset α)) : Generated P ∅ ∅ := by
  simp [Generated, Stable, Joined]

lemma closed_union (hp : Joined P) (h : Stable P H) : Joined (P ∪ H) := by
  intro x hx y hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (hp _ hx _ hy)
  · rw [union_comm x y]
    exact mem_union_right _ (h.2 _ hy _ hx)
  · exact mem_union_right _ (h.2 _ hx _ hy)
  · exact mem_union_right _ (h.1 _ hx _ hy)

def adjoin (P H : Finset (Finset α)) (X : Finset α) :=
  H ∪ (P ∪ H).image (fun y => X ∪ y)

lemma mem_adjoin : Z ∈ adjoin P H X ↔ Z ∈ H ∨ ∃ y ∈ P ∪ H, X ∪ y = Z :=
  mem_union.trans (or_congr Iff.rfl mem_image)

lemma adjoin_stable (hp : Joined P) (h : Stable P H) :
    Stable P (adjoin P H X) := by
  have c := closed_union hp h
  have act {x y} (hx : x ∈ adjoin P H X) (hy : y ∈ P ∪ H) :
      x ∪ y ∈ adjoin P H X := by
    apply mem_adjoin.mpr
    rcases mem_adjoin.mp hx with hx | ⟨u,hu,rfl⟩
    · left
      rcases mem_union.mp hy with hy|hy
      · exact h.2 _ hx _ hy
      · exact h.1 _ hx _ hy
    · exact Or.inr ⟨_, c _ hu _ hy, (union_assoc X u y).symm⟩
  refine ⟨?_, fun _ hx _ hy => act hx (mem_union_left _ hy)⟩
  intro x hx y hy
  rcases mem_adjoin.mp hy with hyo | ⟨v,hv,rfl⟩
  · exact act hx (mem_union_right _ hyo)
  rcases mem_adjoin.mp hx with hxo | ⟨u,hu,rfl⟩
  · rw [union_comm]
    exact act hy (mem_union_right _ hxo)
  refine mem_adjoin.mpr (Or.inr ⟨_, c _ hu _ hv, ?_⟩)
  rw [← union_assoc, ← union_assoc, union_right_comm X u X, union_self]

lemma generated_adjoin (hp : Joined P) (h0 : ∅ ∈ P) (h : Generated P N H) (x : Finset α) :
    Generated P (insert x N) (adjoin P H x) := by
  refine ⟨adjoin_stable hp h.1, ?_, ?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_adjoin.mpr (Or.inr ⟨∅, mem_union_left _ h0, union_empty _⟩)
    · exact mem_union_left _ (h.2.1 hy)
  · intro G g hg
    have hg' := h.2.2 G g (fun _ hy => hg (mem_insert_of_mem hy))
    have xg := hg (mem_insert_self ..)
    intro z hz
    rcases mem_adjoin.mp hz with a | ⟨y,hy,rfl⟩
    · exact hg' a
    rcases mem_union.mp hy with b|b
    · exact g.2 _ xg _ b
    · exact g.1 _ xg _ (hg' b)

lemma generated_exists (hp : Joined P) (h0 : ∅ ∈ P) (N : Finset (Finset α)) :
    ∃ H, Generated P N H := by
  induction N using Finset.induction_on with
  | empty => exact ⟨_, generated_empty _⟩
  | insert x s _ ih =>
    obtain ⟨H,hH⟩ := ih
    exact ⟨_, generated_adjoin hp h0 hH x⟩

lemma generated_unique {K : Finset (Finset α)}
    (h : Generated P N H) (k : Generated P N K) : H = K :=
  Subset.antisymm (h.2.2 K k.1 k.2.1) (k.2.2 H h.1 h.2.1)

theorem negative_only (hp : Joined P) (h0 : ∅ ∈ P) (g : Finset α → ℤ)
    (test : ∀ N ⊆ S.powerset, (∀ x ∈ N, g x < 0) →
      ∀ K, Generated P N K → 0 ≤ ∑ x ∈ K, g x)
    (sub : H ⊆ S.powerset) (hh : Stable P H) : 0 ≤ ∑ x ∈ H, g x := by
  let A := H.filter fun x => g x < 0
  obtain ⟨K,hK⟩ := generated_exists hp h0 A
  have ah : A ⊆ H := filter_subset _ _
  have kh := hK.2.2 H hh ah
  have b := test A (ah.trans sub) (fun x hx => (mem_filter.mp hx).2) K hK
  refine b.trans (sum_le_sum_of_subset_of_nonneg kh ?_)
  intro x hx hx'
  exact le_of_not_gt fun hneg => hx' (hK.2.1 (mem_filter.mpr ⟨hx,hneg⟩))

theorem local_test (hF : Joined F) (hP : P ⊆ F) (hin : P ⊆ S.powerset)
    (hp : Joined P) (h0 : ∅ ∈ P)
    (hw : ∀ i ∈ S, 0 ≤ w i) (pos : ∃ i ∈ S, 0 < w i)
    (test : ∀ N ⊆ S.powerset, (∀ x ∈ N, charge S w x < 0) →
      ∀ K, Generated P N K → 0 ≤ ∑ x ∈ K, charge S w x) :
    ∃ i ∈ S, #F ≤ 2 * #(F.filter fun x => i ∈ x) :=
  frequent hF hP hin hw pos (fun _ sub hh => negative_only hp h0 _ test sub hh)

end Frankl.LocalWeights
