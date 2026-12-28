module

public import Frankl.PackedLinks

/-!
# The exact local criterion for linear systems and its necessity in general
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ}

def SimpleLinks (V : Finset α) (P : CubeFamily α) :=
  ∀ i ∈ V, ∀ j ∈ V.erase i, #((link P i).filter (j ∈ ·)) ≤ 1

def Priced (V : Finset α) (P : CubeFamily α) (q : α → ℝ) :=
  ∀ i ∈ V, ∃ b : Finset α → ℝ, (∀ X ∈ link P i, 0 ≤ b X) ∧
    (∀ X ∈ link P i, ∀ W ⊆ X, W.Nonempty → b X ≤ price q W) ∧
    q i ≤ ∑ X ∈ link P i, b X

omit [DecidableEq α] in
lemma price_nonneg (p : 0 ≤ q) (W : Finset α) : 0 ≤ price q W := by
  exact div_nonneg (sum_nonneg fun i _ => p i)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

lemma image_le (p : 0 ≤ q) (f : Finset α → Finset α) (P : CubeFamily α) :
    ∑ W ∈ P.image f, price q W ≤ ∑ X ∈ P, price q (f X) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert X P o ih =>
    rw [image_insert,sum_insert o]
    by_cases e : f X ∈ P.image f
    · rw [insert_eq_of_mem e]
      exact ih.trans (le_add_of_nonneg_left (price_nonneg p _))
    rw [sum_insert e]
    exact add_le_add_right ih _

lemma choice_price (q : α → ℝ) (n : ∅ ∉ P) :
    ∃ f : Finset α → Finset α, ∀ X ∈ P, f X ⊆ X ∧ (f X).Nonempty ∧
      ∀ W ⊆ X, W.Nonempty → price q (f X) ≤ price q W := by
  classical
  have g (X : Finset α) (x : X ∈ P) : ∃ U : Finset α, U ⊆ X ∧ U.Nonempty ∧
      ∀ W ⊆ X, W.Nonempty → price q U ≤ price q W := by
    have y : X ∈ X.powerset.erase ∅ := mem_erase.mpr
      ⟨fun e => n (e ▸ x),mem_powerset.mpr Subset.rfl⟩
    obtain ⟨U,u,s⟩ := exists_min_image _ (price q) ⟨X,y⟩
    obtain ⟨e,a⟩ := mem_erase.mp u
    exact ⟨U,mem_powerset.mp a,ne_empty_iff_nonempty.mp e,fun W w v =>
      s W (mem_erase.mpr ⟨ne_empty_iff_nonempty.mpr v,mem_powerset.mpr w⟩)⟩
  choose! f s using g
  exact ⟨f,s⟩

theorem necessity (p : P ⊆ V.powerset) (w : 0 ≤ q) (f : FaceTest V P q)
    (n : ∀ i ∈ V, ∅ ∉ link P i) : Priced V P q := by
  intro i hi
  obtain ⟨g,m⟩ := choice_price q (n i hi)
  have a : (link P i).image g ⊆ (V.erase i).powerset := by
    intro W h
    obtain ⟨X,x,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr ((m X x).1.trans (mem_powerset.mp (link_fit p i x)))
  have e : ∅ ∉ (link P i).image g := by
    intro y
    obtain ⟨X,x,c⟩ := mem_image.mp y
    exact ne_empty_iff_nonempty.mpr (m X x).2.1 c
  refine ⟨fun X => price q (g X),fun _ _ => price_nonneg w _,fun X x => (m X x).2.2,?_⟩
  exact (chosen_price f (fun j _ => w j) hi a e (fun X x =>
    ⟨_,mem_image_of_mem _ x,(m X x).1⟩)).trans (image_le w g _)

theorem linear_suffices (p : P ⊆ V.powerset) (w : 0 ≤ q) (l : SimpleLinks V P)
    (m : Priced V P q) : FaceTest V P q := by
  intro i hi
  obtain ⟨b,n,s,h⟩ := m i hi
  change SingleFace.Pays _ _ _ (event V P i)
  rw [link_hit]
  exact share (link_fit p i) (fun _ => q) b (fun _ _ => w) n s (full_budget (l i hi) w) h

theorem linear_iff (p : P ⊆ V.powerset) (w : 0 ≤ q) (l : SimpleLinks V P)
    (n : ∀ i ∈ V, ∅ ∉ link P i) : Extensions V P q ↔ Priced V P q := by
  rw [extension_faces p (fun i _ => w i)]
  exact ⟨fun h => necessity p w h n,linear_suffices p w l⟩

end Frankl.FactorCosts
