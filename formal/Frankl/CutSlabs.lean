module

public import Frankl.HeightBands

/-!
# Retaining the lowest occupied band in each surviving edge
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D b : ℝ} {f : α → ℕ} {y : α → ℝ} {r L u a : ℕ}

def bottom (g : α → ℕ) (X : Finset α) := X.filter fun i => ∀ j ∈ X, g i ≤ g j

def ValidSets (E : CubeFamily α) (c : Finset α → Finset α) (W : Finset α → α → Finset α) :=
  ∀ X ∈ E, c X ⊆ X ∧ 2 ≤ #(c X) ∧
    ∀ i ∈ c X, W X i ⊆ (c X).erase i ∧ (W X i).Nonempty

noncomputable def spend (E : CubeFamily α) (c : Finset α → Finset α)
    (W : Finset α → α → Finset α) (y : α → ℝ) (i : α) :=
  ∑ X ∈ E with i ∈ c X, FactorCosts.price y (W X i)

lemma den_gt (h : 2 ≤ r) : 1 < den r :=
  lt_of_lt_of_le (by norm_num [den] : 1 < den 2) (den_mono h)

lemma price_step (p : P ⊆ V.powerset) (v : Uniform P r) (h : 2 ≤ r)
    (z : 0 ≤ y) (s : ∀ i ∈ V, (∑ X ∈ P with i ∈ X, rate y (X.erase i)) < y i)
    (x : X ∈ P) (o : i ∈ X) (a : j ∈ petal y (X.erase i)) :
    y j < den r*y i := by
  have l : rate y (X.erase i) < y i := lt_of_le_of_lt
    (single_le_sum (f:=fun T => rate y (T.erase i))
      (fun _ _ => price_nonneg z _) (mem_filter.mpr ⟨x,o⟩))
    (s _ (mem_powerset.mp (p x) o))
  have t := optimal y (skip_one (show 2 ≤ #X by rw [v X x];omega) o)
  have m : #(petal y (X.erase i)) ≤ r := by
    have b := card_le_card t.1
    rwa [card_erase_of_mem o,v X x,Nat.add_sub_cancel] at b
  have g := mul_le_mul_of_nonneg_right (den_mono m) (price_nonneg z (petal y (X.erase i)))
  rw [value _ t.2.1] at g
  exact lt_of_le_of_lt ((single_le_sum (fun k _ => z k) a).trans g)
    (mul_lt_mul_of_pos_left l (den_pos (by omega)))

lemma bottom_choice (p : P ⊆ V.powerset) (v : Uniform P r) (h : 2 ≤ r)
    (z : 0 ≤ y) (s : ∀ i ∈ V, (∑ X ∈ P with i ∈ X, rate y (X.erase i)) < y i)
    (w : Heights V y (den r) b f) (d : 0 < L) (u : ℕ) :
    ValidSets (P \ removed P f L u) (bottom (fun i => groupAt L u (f i)))
      (fun X i => petal y (X.erase i)) := by
  let g := fun i => groupAt L u (f i)
  intro X hx
  obtain ⟨x,k⟩ := mem_sdiff.mp hx
  have a (i : α) (e : i ∈ bottom g X) : petal y (X.erase i) ⊆ (bottom g X).erase i ∧
      (petal y (X.erase i)).Nonempty := by
    obtain ⟨ix,m⟩ := mem_filter.mp e
    have t := optimal y (skip_one (show 2 ≤ #X by rw [v X x];omega) ix)
    refine ⟨fun j hy => ?_,t.2.1⟩
    obtain ⟨o,jx⟩ := mem_erase.mp (t.1 hy)
    have f0 : ¬top L (f i) u := fun e => k (mem_filter.mpr ⟨x,i,ix,e⟩)
    have l : g j ≤ g i := group_step d f0
      (w.level (den_gt h) (mem_powerset.mp (p x) ix) (mem_powerset.mp (p x) jx)
        (price_step p v h z s x ix hy))
    exact mem_erase.mpr ⟨o,mem_filter.mpr ⟨jx,fun j q => l.trans (m j q)⟩⟩
  refine ⟨filter_subset ..,?_,a⟩
  obtain ⟨i,ix,m⟩ := exists_min_image X g
    (card_pos.mp (show 0 < #X by rw [v X x];omega))
  have e : i ∈ bottom g X := mem_filter.mpr ⟨ix,m⟩
  obtain ⟨j,bj⟩ := (a i e).2
  obtain ⟨o,y'⟩ := mem_erase.mp ((a i e).1 bj)
  exact one_lt_card.mpr ⟨j,y',i,e,o⟩



omit [DecidableEq α] in
lemma bottom_eq {g : α → ℕ} (a : i ∈ bottom g X) (e : j ∈ bottom g X) :
    g i = g j := by
  obtain ⟨x,m⟩ := mem_filter.mp a
  obtain ⟨y,n⟩ := mem_filter.mp e
  exact le_antisymm (m j y) (n i x)

lemma bottom_spend {g : α → ℕ} {w : ℕ → ℝ}
    (l : H ⊆ P) (z : 0 ≤ y)
    (h : ValidSets H (bottom g) (fun X i => petal y (X.erase i)))
    (a : 0 < w (g i))
    (s : (∑ X ∈ P with i ∈ X, rate y (X.erase i)) < y i) :
    spend H (bottom g) (fun X i => petal y (X.erase i))
      (fun j => w (g j)*y j) i < w (g i)*y i := by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left s a)
  rw [spend,mul_sum]
  have m : H.filter (fun X => i ∈ bottom g X) ⊆ P.filter (i ∈ ·) :=
    fun _ x => mem_filter.mpr ⟨l (mem_filter.mp x).1,(mem_filter.mp (mem_filter.mp x).2).1⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg m
    (fun X _ _ => mul_nonneg a.le (price_nonneg z _)))
  intro X x
  obtain ⟨v,b⟩ := mem_filter.mp x
  have e := (h X v).2.2 i b
  rw [DegreeBound.rate,FactorCosts.price,FactorCosts.price,← mul_div_assoc,mul_sum]
  apply congrArg (· / _)
  exact sum_congr rfl (fun j u => by rw [bottom_eq (mem_of_mem_erase (e.1 u)) b])

theorem compress (p : P ⊆ V.powerset) (v : Uniform P r) (h : 2 ≤ r)
    (g : V.Nonempty) (l : SimpleLinks V P) (f : ¬FC V P) (a0 : 0 < a) :
    ∃ E ⊆ P, a*(#P-#E) ≤ #P ∧ ∃ c W b, ValidSets E c W ∧
      (∀ i ∈ V, 1 ≤ b i ∧ b i ≤ den r ^ ((r+1)*a)) ∧
      ∀ i ∈ V, spend E c W b i < b i := by
  obtain ⟨y,z,t,s⟩ := simultaneous p g l f
  obtain ⟨b,d,o⟩ := heights g t (den_gt h)
  let L := (r+1)*a
  have e : 0 < L := by unfold L; positivity
  obtain ⟨u,_,m⟩ := pick_shift d e v
  let G := fun i => groupAt L u (d i)
  let w := factor L u (den r) b
  let E := P \ removed P d L u
  have k := bottom_choice p v h z s o e u
  refine ⟨E,sdiff_subset,?_,bottom G,fun X i => petal y (X.erase i),
    fun j => w (G j)*y j,k,fun i x => o.range (den_gt h) x e u,?_⟩
  · have w0 : removed P d L u ⊆ P := filter_subset ..
    dsimp only [E]
    rw [card_sdiff_of_subset w0,Nat.sub_sub_self (card_le_card w0)]
    unfold L at m
    rw [mul_assoc] at m
    exact Nat.le_of_mul_le_mul_left m (by omega)
  intro i x
  refine bottom_spend sdiff_subset z k ?_ (s i x)
  have b0 := o.1
  have d0 := den_gt h
  unfold w factor
  positivity


end Frankl.FiniteThreshold
