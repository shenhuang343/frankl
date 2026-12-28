module

public import Frankl.PetalDeficit

/-!
# Choosing a smallest minimizing subset on one edge
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q y c : α → ℝ} {r s : ℕ} {a b t : α}

noncomputable def den (s : ℕ) : ℝ := 2^s-1

lemma den_pos (z : 0 < s) : 0 < den s :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) z.ne')

lemma den_mono (u : s ≤ r) : den s ≤ den r :=
  sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u) le_rfl

omit [DecidableEq α] in
lemma value (y : α → ℝ) (s : X.Nonempty) :
    den #X * FactorCosts.price y X = ∑ j ∈ X, y j := by
  have p := den_pos (card_pos.mpr s)
  change den #X * ((∑ j ∈ X, y j) / den #X) = _
  field_simp

lemma best_same_size (e : X.Nonempty) (h : W ⊆ X) (n : #W = #(petal y X)) :
    ∑ j ∈ petal y X, y j ≤ ∑ j ∈ W, y j := by
  have a := optimal y e
  have b := card_pos.mpr a.2.1
  have w : W.Nonempty := card_pos.mp (n.symm ▸ b)
  have u := mul_le_mul_of_nonneg_left (a.2.2 W h w) (den_pos b).le
  rw [rate,value _ a.2.1,← n,value _ w] at u
  exact u

lemma exchange (h : t ∈ X) (o : j ∉ X) (y : α → ℝ) :
    #(insert j (X.erase t)) = #X ∧
    (∑ i ∈ insert j (X.erase t), y i) = (∑ i ∈ X, y i) + y j - y t := by
  have a : j ∉ X.erase t := fun z => o (mem_of_mem_erase z)
  rw [card_insert_of_notMem a,card_erase_add_one h,sum_insert a]
  exact ⟨rfl, by linarith only [add_sum_erase X y h]⟩

lemma outranks (e : X.Nonempty) (h : i ∈ petal y X) (jX : j ∈ X) (o : j ∉ petal y X) :
    y i ≤ y j := by
  obtain ⟨n,m⟩ := exchange h o y
  have a := best_same_size e
    (insert_subset jX ((erase_subset ..).trans (optimal y e).1)) n
  linarith only [a,m]



lemma offer (W : Finset α) (h : W ⊆ X) (n : W.Nonempty) (y : α → ℝ) :
    den #W * rate y X ≤ ∑ i ∈ W, y i := by
  rw [← value y n]
  exact mul_le_mul_of_nonneg_left ((optimal _ (n.mono h)).2.2 _ h n)
    (den_pos (card_pos.mpr n)).le

lemma swapped_offer (h : W ⊆ X.erase j) (n : W.Nonempty) (g : j ∈ X)
    {d : ℝ} (pos : 0 ≤ d) (m : y j - y i ≤ d) :
    den #W * rate y (X.erase i) ≤ (∑ t ∈ W, y t) + d := by
  obtain ⟨a,o⟩ := subset_erase.mp h
  by_cases u : i ∈ W
  · have e : j ≠ i := fun E => o (E.symm ▸ u)
    have b : insert j (W.erase i) ⊆ X.erase i := subset_erase.mpr ⟨insert_subset g ((erase_subset i W).trans a),
      by simp [Ne.symm e]⟩
    have z := offer _ b ⟨_,mem_insert_self ..⟩ y
    obtain ⟨l,x⟩ := exchange u o y
    rw [l,x] at z
    linarith only [z,m]
  exact (offer _ (subset_erase.mpr ⟨a,u⟩) n y).trans (le_add_of_nonneg_right pos)

lemma skip_one (s : 2 ≤ #X) (h : i ∈ X) : (X.erase i).Nonempty := by
  rw [← card_pos,card_erase_of_mem h]
  omega

structure Core (y : α → ℝ) (X Y : Finset α) (j : α) : Prop where
  inside : Y ⊆ X
  nonempty : Y.Nonempty
  center : j ∈ X
  outside : j ∉ Y
  small : ∀ i ∈ Y, y i ≤ y j
  large : ∀ k ∈ X, k ∉ Y → y j ≤ y k
  least : ∀ i ∈ X, #Y ≤ #(petal y (X.erase i))
  cost : rate y (X.erase j) = FactorCosts.price y Y

lemma trim (s : 2 ≤ #X) (h : i ∈ X) (e : W = petal y (X.erase i))
    (p : a ∈ insert i W) (g : ∀ t ∈ insert i W, y t ≤ y a) :
    ∀ t ∈ (insert i W).erase a, ∀ b ∈ X, b ∉ (insert i W).erase a → y t ≤ y b := by
  intro t u b v o
  have m := mem_of_mem_erase u
  by_cases r : b = a
  · subst b
    exact g _ m
  have l : b ∉ insert i W := fun w => o (mem_erase.mpr ⟨r,w⟩)
  have r' : b ≠ i ∧ b ∉ W := by simpa using l
  have b' := mem_erase.mpr ⟨r'.1,v⟩
  have L (k : α) (hk : k ∈ W) : y k ≤ y b :=
    outranks (skip_one s h) (e ▸ hk) b' (by rw [← e];exact r'.2)
  rcases mem_insert.mp m with rfl|m
  · exact (g _ (mem_insert_self ..)).trans (L _ ((mem_insert.mp p).resolve_left
      (Ne.symm (mem_erase.mp u).1)))
  exact L _ m



lemma shift_cost {u v b c d r' : ℝ} (p : 0 < u) (w : u ≤ v) (e : b ≤ c)
    (g : u*c-u*b = d) (z : v*c ≤ v*r' + d) : b ≤ r' := by
  have h := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr e)
  apply le_of_mul_le_mul_left _ (p.trans_le w)
  linarith only [h,g,z]

theorem core_exists (s : 2 ≤ #X) (y : α → ℝ) :
    ∃ Y j, Core y X Y j := by
  obtain ⟨i,h,m⟩ := exists_min_image X (fun i => #(petal y (X.erase i)))
    (card_pos.mp (by omega))
  let W := petal y (X.erase i)
  have z := optimal y (skip_one s h)
  have o : i ∉ W := (subset_erase.mp z.1).2
  let L := insert i W
  have u : i ∈ L := mem_insert_self ..
  have l : L ⊆ X := insert_subset h (subset_erase.mp z.1).1
  obtain ⟨a,v,g⟩ := exists_max_image L y ⟨i,u⟩
  let Y := L.erase a
  have e : #Y = #W := by simp [Y,card_erase_of_mem v,L,card_insert_of_notMem o]
  have N : Y.Nonempty := card_pos.mp (e.symm ▸ card_pos.mpr z.2.1)
  have p : Y ⊆ X := (erase_subset ..).trans l
  have t : a ∈ X \ Y := mem_sdiff.mpr ⟨l v,notMem_erase _ _⟩
  obtain ⟨j,k,b⟩ := exists_min_image (X \ Y) y ⟨a,t⟩
  have jx := (mem_sdiff.mp k).1
  have jo := (mem_sdiff.mp k).2
  have f (i' : α) (h' : i' ∈ X) : #Y ≤ #(petal y (X.erase i')) := e.le.trans (m i' h')
  refine ⟨Y,j,p,N,jx,jo,fun w x => trim s h (W:=W) rfl v g _ x j jx jo,
    fun w x o => b w (mem_sdiff.mpr ⟨x,o⟩),f,?_⟩
  have r := optimal y (skip_one s jx)
  refine le_antisymm (r.2.2 _ (subset_erase.mpr ⟨p,jo⟩) N) ?_
  have D := den_pos (card_pos.mpr N)
  have E : den #Y * rate y (X.erase i) - den #Y * FactorCosts.price y Y = y a - y i := by
    rw [value y N,e,rate,value y z.2.1]
    have t' : ∑ t ∈ L, y t = y i + ∑ t ∈ W, y t := sum_insert o
    change (∑ t ∈ W, y t) - ∑ t ∈ L.erase a, y t = _
    linarith only [t',add_sum_erase L y v]
  have P' := sub_nonneg.mpr (g i u)
  refine shift_cost D (den_mono (f j jx))
    (le_of_mul_le_mul_left (show den #Y * FactorCosts.price y Y ≤
      den #Y * rate y (X.erase i) by linarith only [P',E]) D) E ?_
  have h' := swapped_offer (i:=i) r.1 r.2.1 jx P' (sub_le_sub (b a t) le_rfl)
  rw [← value y r.2.1] at h'
  exact h'


end Frankl.DegreeBound
