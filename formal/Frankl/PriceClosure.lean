module

public import Frankl.SlicePrice

/-!
# A superadditive majorant without increasing the point cap
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} {c q : T → ℝ} {r : ℕ} {v x y : ℝ}

def Basket.pair (a b : Basket T) : Basket T where
  slots := a.slots ⊕ b.slots
  draw := Sum.elim a.draw b.draw

lemma Basket.pair_sum (a b : Basket T) (q : T → ℝ) :
    (a.pair b).total q = a.total q+b.total q :=
  Fintype.sum_sum_type (fun i => q (Sum.elim a.draw b.draw i))

def menuValues (c q : T → ℝ) (x : ℝ) : Set ℝ :=
  {s | ∃ w : Basket T, w.total c ≤ x ∧ s=w.total q}

noncomputable def majorant (c q : T → ℝ) (x : ℝ) :=
  sSup (menuValues c q x)

lemma empty_menu (c q : T → ℝ) (h : 0 ≤ x) :
    0 ∈ menuValues c q x :=
  ⟨{ slots := Empty, draw := Empty.elim },by simpa [Basket.total] using h,by simp [Basket.total]⟩

lemma menu_cap (p : Prices r c q v) (u : x < 1) :
    v ∈ upperBounds (menuValues c q x) := by
  rintro _ ⟨w,h,rfl⟩
  exact p.2.2 ⟨w,h.trans_lt u⟩

lemma majorant_range (p : Prices r c q v) (t : 0 ≤ x) (u : x < 1) :
    0 ≤ majorant c q x ∧ majorant c q x ≤ v :=
  ⟨le_csSup ⟨_,menu_cap p u⟩ (empty_menu c q t),csSup_le ⟨_,empty_menu c q t⟩
    (menu_cap p u)⟩

lemma raises (p : Prices r c q v) (w : T) (h : c w < 1) :
    q w ≤ majorant c q (c w) := by
  apply le_csSup ⟨_,menu_cap p h⟩
  exact ⟨{ slots := Unit, draw := fun _ => w },by simp [Basket.total],by simp [Basket.total]⟩

lemma majorant_super (p : Prices r c q v) (t : 0 ≤ x) (u : 0 ≤ y) (e : x+y < 1) :
    majorant c q x + majorant c q y ≤ majorant c q (x+y) := by
  rw [←le_sub_iff_add_le]
  refine csSup_le ⟨_,empty_menu c q t⟩ ?_
  rintro _ ⟨a,h,rfl⟩
  rw [le_sub_iff_add_le,←le_sub_iff_add_le']
  refine csSup_le ⟨_,empty_menu c q u⟩ ?_
  rintro _ ⟨b,l,rfl⟩
  rw [le_sub_iff_add_le']
  apply le_csSup ⟨_,menu_cap p e⟩
  exact ⟨a.pair b,by rw [Basket.pair_sum];exact add_le_add h l,(a.pair_sum b q).symm⟩

def SuperPrice (r : ℕ) (c : T → ℝ) (g : ℝ → ℝ) (v : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x < 1 → 0 ≤ g x ∧ g x ≤ v) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → x+y < 1 → g x+g y ≤ g (x+y)) ∧
    ∀ e : LabelRow r c, (r:ℝ)+1 ≤ e.demand.total (g ∘ c)

theorem closure_price (h : ∀ t, c t < 1) (p : Prices r c q v) :
    SuperPrice r c (majorant c q) v := by
  refine ⟨fun _ => majorant_range p,fun _ _ => majorant_super p,fun e => ?_⟩
  refine (p.2.1 e).trans (sum_le_sum fun i _ => ?_)
  exact raises p _ (h _)


variable {g : ℝ → ℝ}

omit [DecidableEq α] in
lemma super_pay (p : SuperPrice r c g v) (z : α → ℝ)
    (w : ∀ i, 0 ≤ z i) (h : ∑ i ∈ S, z i < 1) :
    ∑ i ∈ S, g (z i) ≤ g (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact (p.1 _ le_rfl zero_lt_one).1
  | @insert i S o ih =>
    rw [sum_insert o] at h
    rw [sum_insert o,sum_insert o]
    refine (add_le_add_right (ih (lt_of_le_of_lt (le_add_of_nonneg_left (w i)) h)) _).trans ?_
    exact p.2.1 _ _ (w i) (sum_nonneg fun j _ => w j) h

lemma price_of_super (a : ∀ t, 0 ≤ c t) (h : ∀ t, c t < 1) (p : SuperPrice r c g v) :
    Prices r c (g ∘ c) v := by
  refine ⟨⟨fun i => (p.1 _ (a i) (h i)).1,fun i => (p.1 _ (a i) (h i)).2⟩,p.2.2,?_⟩
  intro x
  have e : (∑ i, c (x.val.draw i)) < 1 := x.property
  exact (super_pay p _ (fun _ => a _) e).trans (p.1 _ (sum_nonneg fun _ _ => a _) e).2

theorem super_iff [DecidableEq T] (a : ∀ t, 0 ≤ c t) (h : ∀ t, c t < 1) :
    Limits r c v ↔ ∃ g, SuperPrice r c g v := by
  refine ⟨fun d => ?_,fun ⟨_,p⟩ => limits_of_price (price_of_super a h p)⟩
  obtain ⟨q,p⟩ := price_exists d a h
  exact ⟨majorant c q,closure_price h p⟩

end Frankl.FiniteThreshold
