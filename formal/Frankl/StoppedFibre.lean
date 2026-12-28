module

public import Frankl.StopTail

/-!
# Stopping yields a local inequality for every stable fibre

The weighted estimate at an empty prefix is a hypothesis. The weight
which is larger on a stable fibre is monotone on its union with the
internal family. There is no need for a limit argument.
-/
@[expose] public section
namespace Frankl.StoppedFibre
open Finset LocalWeights SixTail WeakBias

variable {α : Type*} [DecidableEq α] {P F H : Finset (Finset α)}
    {V X Y : Finset α}

def Stops (P : Finset (Finset α)) (V : Finset α) : Prop :=
  ∀ i ∈ V, 2^#V ≤ 6*#(upper P V i)

def bill (V : Finset α) (X : Finset α) : ℤ := 2*(#X : ℤ) - #V

def WeightTest (V : Finset α) : Prop :=
  ∀ Q ⊆ V.powerset, Joined Q → ∅ ∈ Q → V ∈ Q → Stops Q V →
    ∀ w : Finset α → ℤ, (∀ X ∈ Q, 0 < w X) →
    (∀ X ∈ Q, ∀ Y ∈ Q, X ⊆ Y → w X ≤ w Y) →
    0 ≤ ∑ X ∈ Q, w X * bill V X

lemma stop_top (p : Joined P) (e : ∅ ∈ P) (s : Stops P V) : V ∈ P := by
  apply full_union p e
  intro i hi
  have pos : 0 < (2 : ℕ)^#V := by positivity
  exact card_pos.mp (by have := s i hi; omega)

lemma extension (s : Stops P V) (sub : P ⊆ H) : Stops H V := by
  intro i hi
  have le : upper P V i ⊆ upper H V i := by
    intro X hx
    obtain ⟨a,Y,hY,b,c⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,Y,sub hY,b,c⟩
  exact (s i hi).trans (Nat.mul_le_mul_left _ (card_le_card le))

lemma upper_set (stable : Stable P H) (h : X ∈ H) (hy : Y ∈ P ∪ H) (sub : X ⊆ Y) :
    Y ∈ H := by
  rcases mem_union.mp hy with a|a
  · simpa [union_eq_right.mpr sub] using stable.2 X h Y a
  exact a

theorem positive_stable (test : WeightTest V) (p : Joined P)
    (e : ∅ ∈ P) (s : Stops P V) (pv : P ⊆ V.powerset)
    (hv : H ⊆ V.powerset) (stable : Stable P H) : 0 ≤ ∑ X ∈ H, bill V X := by
  let Q := P ∪ H
  let a := ∑ X ∈ Q, bill V X
  let k : ℤ := |a| + 1
  have pos : 0 < k := by unfold k; positivity
  let w := fun X => 1 + (if X ∈ H then k else 0)
  have mono : ∀ X ∈ Q, ∀ Y ∈ Q, X ⊆ Y → w X ≤ w Y := by
    intro X _ Y hy xy
    by_cases h : X ∈ H
    · simp only [w,h,upper_set stable h hy xy,↓reduceIte,le_refl]
    simp only [w,h,↓reduceIte]
    split <;> omega
  have good := test Q (union_subset pv hv) (closed_union p stable)
    (mem_union_left _ e) (mem_union_left _ (stop_top p e s)) (extension s subset_union_left)
    w (by intro X _; unfold w; split <;> omega) mono
  have sub : {X ∈ Q | X ∈ H} = H := by ext x; simp [Q]
  have eq : (∑ X ∈ Q, w X * bill V X) = a + k*(∑ X ∈ H, bill V X) := by
    simp only [w,add_mul,one_mul,sum_add_distrib,ite_mul,zero_mul]
    rw [← sum_filter,sub,← mul_sum]
  rw [eq] at good
  by_contra! neg
  have b := mul_le_mul_of_nonneg_left (show (∑ X ∈ H, bill V X) ≤ -1 by omega) pos.le
  have : a < k := lt_of_le_of_lt (le_abs_self a) (lt_add_one _)
  omega

theorem internal : fibre F V ∅ = {X ∈ F | X ⊆ V} := by
  ext X
  constructor
  · intro h
    obtain ⟨Y,hy,a,rfl⟩ := mem_fibre.mp h
    have b := sdiff_eq_empty_iff_subset.mp a
    rw [inter_eq_left.mpr b]
    exact mem_filter.mpr ⟨hy,b⟩
  intro h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_fibre.mpr ⟨X,a,sdiff_eq_empty_iff_subset.mpr b,inter_eq_left.mpr b⟩

lemma identity_bill (sub : X ⊆ V) : bill V X = charge V (fun _ => 1) X := by
  simp only [bill,charge,one_mul,sum_sub_distrib,← mul_sum,sum_boole,sum_const,
    nsmul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem local_stop (test : WeightTest V) (f : Joined F) (e : ∅ ∈ F)
    (s : Stops (fibre F V ∅) V) :
    0 ≤ ∑ X ∈ fibre F V ∅, bill V X ∧
    (∑ X ∈ fibre F V ∅, bill V X) ≤ ∑ i ∈ V, (2*(degree F i : ℤ) - #F) := by
  let P := fibre F V ∅
  have pf : P ⊆ F := by unfold P; rw [internal]; exact filter_subset _ _
  have pe : ∅ ∈ P := by unfold P; rw [internal]; simp [e]
  have st (Z : Finset α) : Stable P (fibre F V Z) := fibre_stable f pf fibre_internal
  have ok (Z : Finset α) : 0 ≤ ∑ X ∈ fibre F V Z, bill V X :=
    positive_stable test (st ∅).1 pe s fibre_internal fibre_internal (st Z)
  have mem : ∅ ∈ F.image (fun X => X \ V) := mem_image.mpr ⟨∅,e,by simp⟩
  have b := single_le_sum (f := fun Z => ∑ X ∈ fibre F V Z, bill V X) (fun Z _ => ok Z) mem
  rw [fibres_sum] at b
  refine ⟨ok _,b.trans_eq ?_⟩
  simp_rw [identity_bill (inter_subset_right (s₁ := _) (s₂ := V))]
  rw [charge_sum]
  simp [degree]

end Frankl.StoppedFibre
