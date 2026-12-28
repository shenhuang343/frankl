module

public import Frankl.MissingRow

/-!
# The borderline counts on an eight-set

The two missing ranks are seven and six. We count a missing six-set
twice, once in each order of its omitted elements.
-/
@[expose] public section
namespace Frankl.EightFaces
open Finset LocalWeights MissingRow

variable {α : Type*} [DecidableEq α] {V : Finset α} {P H : Finset (Finset α)}

def absent (H : Finset (Finset α)) (V : Finset α) :=
  V.filter fun i => V.erase i ∉ H

def pairs (H : Finset (Finset α)) (V : Finset α) :=
  (V ×ˢ V).filter fun e => e.1 ≠ e.2 ∧ (V.erase e.1).erase e.2 ∉ H

def forced (H : Finset (Finset α)) (V : Finset α) (w : α → α) :=
  (absent H V ×ˢ V).filter fun e => e.1 ≠ e.2 ∧ w e.1 ≠ e.2

lemma mem_absent {i : α} : i ∈ absent H V ↔ i ∈ V ∧ V.erase i ∉ H :=
  mem_filter

lemma mem_pairs {i j : α} :
    (i, j) ∈ pairs H V ↔ (i ∈ V ∧ j ∈ V) ∧ i ≠ j ∧ (V.erase i).erase j ∉ H :=
  mem_filter.trans (and_congr_left' mem_product)

lemma mem_forced {i j : α} {w : α → α} :
    (i, j) ∈ forced H V w ↔ (i ∈ absent H V ∧ j ∈ V) ∧ i ≠ j ∧ w i ≠ j :=
  mem_filter.trans (and_congr_left' mem_product)

def Witness (H : Finset (Finset α)) (V : Finset α) (w : α → α) :=
  ∀ i ∈ absent H V, uncovered H (V.erase i) (w i)

lemma witnesses (h : Joined H) (v : #V = 8) :
    ∃ w : α → α, Witness H V w := by
  have hx (i : α) : ∃ j, i ∈ absent H V → uncovered H (V.erase i) j := by
    by_cases hi : i ∈ absent H V
    · obtain ⟨iv,no⟩ := mem_absent.mp hi
      have ne : (V.erase i).Nonempty := by
        rw [← card_pos, card_erase_of_mem iv, v]
        decide
      obtain ⟨j,hj⟩ := missing_point h no ne
      exact ⟨j,fun _ => hj⟩
    · exact ⟨i,fun a => (hi a).elim⟩
  choose w hw using hx
  exact ⟨w,hw⟩

lemma forced_sub {w : α → α} (hw : Witness H V w) : forced H V w ⊆ pairs H V := by
  rintro ⟨i,j⟩ h
  obtain ⟨⟨hi,hj⟩,ne,diff⟩ := mem_forced.mp h
  obtain ⟨hit,out⟩ := hw i hi
  refine mem_pairs.mpr ⟨⟨(mem_absent.mp hi).1,hj⟩,ne,fun yes => ?_⟩
  exact out _ yes (erase_subset j (V.erase i)) (mem_erase.mpr ⟨diff,hit⟩)

lemma count_forced {w : α → α} (hw : Witness H V w) (v : #V = 8) :
    #(forced H V w) = #(absent H V) * 6 := by
  unfold forced
  rw [card_filter, sum_product]
  have eq (i) (hi : i ∈ absent H V) :
      (∑ j ∈ V, if i ≠ j ∧ w i ≠ j then 1 else 0) = (6 : ℕ) := by
    have e : V.filter (fun j => i ≠ j ∧ w i ≠ j) = (V.erase i).erase (w i) := by
      ext j
      simp only [mem_filter, mem_erase, ne_comm (a := i), ne_comm (a := w i)]
      tauto
    rw [← card_filter, e, card_erase_of_mem (hw i hi).1,
      card_erase_of_mem (mem_absent.mp hi).1, v]
  calc
    _ = ∑ _i ∈ absent H V, (6 : ℕ) := sum_congr rfl eq
    _ = _ := by simp

lemma pair_count (h : Joined H) (v : #V = 8) :
    #(absent H V) * 6 ≤ #(pairs H V) := by
  obtain ⟨w,hw⟩ := witnesses h v
  rw [← count_forced hw v]
  exact card_le_card (forced_sub hw)

/-- Each j occurs in a required row missing a second point of V.
This suffices to rule out a star of exactly seven missing faces. -/
def Across (P : Finset (Finset α)) (V : Finset α) :=
  ∀ j ∈ V, ∃ i ∈ V, i ≠ j ∧ ∃ A ∈ P, j ∈ A ∧ A ⊆ V.erase i

lemma across_of_free (v : #V = 8)
    (free : ∀ j ∈ V, ∃ T ⊆ V.erase j, #T = 5 ∧
      ∀ A ∈ P, A ⊆ T → A = ∅)
    (hit : ∀ B ⊆ V, #B = 6 → ∃ A ∈ P, A ⊆ B ∧ A ≠ ∅) : Across P V := by
  intro j hj
  obtain ⟨T, sub, size, no⟩ := free j hj
  have nj : j ∉ T := fun h => notMem_erase j V (sub h)
  have inside : insert j T ⊆ V := insert_subset hj (sub.trans (erase_subset j V))
  have six : #(insert j T) = 6 := by rw [card_insert_of_notMem nj, size]
  obtain ⟨A,ha,suba,ne⟩ := hit _ inside six
  have ja : j ∈ A := by
    by_contra miss
    apply ne
    refine no A ha (fun x hx => ?_)
    rcases mem_insert.mp (suba hx) with rfl | h
    · exact (miss hx).elim
    · exact h
  have out : ¬ V ⊆ insert j T := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨i,hi,avoid⟩ := not_subset.mp out
  refine ⟨i,hi,fun e => avoid (mem_insert.mpr (Or.inl e)),A,ha,ja,?_⟩
  intro x hx
  exact mem_erase.mpr ⟨fun e => avoid (e ▸ suba hx),inside (suba hx)⟩

lemma present_pair {w : α → α} (eq : forced H V w = pairs H V)
    {i j : α} (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j)
    (out : i ∉ absent H V ∨ w i = j) : (V.erase i).erase j ∈ H := by
  by_contra miss
  have hp := (mem_pairs (H:=H)).mpr ⟨⟨hi,hj⟩,ne,miss⟩
  rw [← eq] at hp
  obtain ⟨⟨hin,_⟩,_,diff⟩ := mem_forced.mp hp
  exact out.elim (fun h => h hin) diff

theorem all_absent {w : α → α} (h : Stable P H) (ac : Across P V)
    (hw : Witness H V w) (eq : forced H V w = pairs H V)
    (ne : (absent H V).Nonempty) : absent H V = V := by
  obtain ⟨k,hk⟩ := ne
  have kv := (mem_absent.mp hk).1
  have unique (j : α) (hj : j ∈ V) (out : j ∉ absent H V) : w k = j := by
    have diff : j ≠ k := fun e => out (e.symm ▸ hk)
    have yes := present_pair eq hj kv diff (Or.inl out)
    rw [erase_right_comm] at yes
    by_contra away
    exact (hw k hk).2 _ yes (erase_subset j _) (mem_erase.mpr ⟨away,(hw k hk).1⟩)
  refine Subset.antisymm (filter_subset _ _) ?_
  intro j hj
  by_contra out
  obtain ⟨i,hi,diff,A,hA,ja,sub⟩ := ac j hj
  have him : i ∈ absent H V := by
    by_contra notin
    exact diff ((unique i hi notin).symm.trans (unique j hj out))
  have yes := present_pair eq hj hi diff.symm (Or.inl out)
  rw [erase_right_comm] at yes
  have close := h.2 _ yes _ hA
  have unite : (V.erase i).erase j ∪ A = V.erase i := by
    refine Subset.antisymm (union_subset (erase_subset j _) sub) ?_
    intro x hx
    by_cases xj : x = j
    · exact mem_union_right _ (xj.symm ▸ ja)
    · exact mem_union_left _ (mem_erase.mpr ⟨xj,hx⟩)
  rw [unite] at close
  exact (mem_absent.mp him).2 close

theorem no_singletons (h : Stable P H) (ac : Across P V) (v : #V = 8)
    (ne : (absent H V).Nonempty) (tight : #(pairs H V) = #(absent H V)*6) :
    ∀ i ∈ V, {i} ∉ H := by
  obtain ⟨w,hw⟩ := witnesses h.1 v
  have eq := eq_of_subset_of_card_le (forced_sub hw) (tight.trans (count_forced hw v).symm).le
  have all := all_absent h ac hw eq ne
  intro i hi sing
  have ia : i ∈ absent H V := all.symm ▸ hi
  obtain ⟨diff,wv⟩ := mem_erase.mp (hw i ia).1
  have yes := present_pair eq hi wv diff.symm (Or.inr rfl)
  have close := h.1 _ yes _ sing
  have unite : (V.erase i).erase (w i) ∪ {i} = V.erase (w i) := by
    rw [erase_right_comm, union_singleton, insert_erase (mem_erase.mpr ⟨diff.symm,hi⟩)]
  rw [unite] at close
  have wa : w i ∈ absent H V := all.symm ▸ wv
  exact (mem_absent.mp wa).2 close


/-- Missing counts on a present eight-set. r counts ordered omissions of
two points and p counts single omissions. The scale is 336. -/
lemma balance (p r d₁ d₂ d₃ d₄ d₅ : ℕ) (hp : p ≤ 8) (hr : 6*p ≤ r)
    (a : r ≤ 42*d₁) (b : 2*r ≤ 12*d₂) (c : 3*r ≤ 6*d₃)
    (d : 20*r ≤ 24*d₄) (e : 5*r ≤ 6*d₅)
    (strict : 0 < p → r = 6*p → d₁ = 8) :
    2772*r + 41580*p ≤ 4158*d₁ + 4620*d₂ + 4950*d₃ + 4752*d₄ + 2772*d₅ := by
  have low : 9515*r ≤ 4620*d₂ + 4950*d₃ + 4752*d₄ + 2772*d₅ := by omega
  by_cases positive : 0 < p
  · by_cases eq : r = 6*p
    · have := strict positive eq
      omega
    · omega
  · omega

theorem present_test (h : Stable P H) (ac : Across P V) (v : #V = 8)
    (p r d₁ d₂ d₃ d₄ d₅ : ℕ)
    (hp : p = #(absent H V)) (hr : r = #(pairs H V))
    (single : d₁ = #(V.filter fun i => {i} ∉ H))
    (a : r ≤ 42*d₁) (b : 2*r ≤ 12*d₂) (c : 3*r ≤ 6*d₃)
    (d : 20*r ≤ 24*d₄) (e : 5*r ≤ 6*d₅) :
    2772*r + 41580*p ≤ 4158*d₁ + 4620*d₂ + 4950*d₃ + 4752*d₄ + 2772*d₅ := by
  have cap : #(absent H V) ≤ #V := card_le_card (filter_subset _ _)
  have lower := pair_count h.1 v
  apply balance p r d₁ d₂ d₃ d₄ d₅ (by omega) (by omega) a b c d e
  intro pos eq
  have miss := no_singletons h ac v (card_pos.mp (by omega)) (by omega)
  rw [single, filter_true_of_mem miss, v]

end Frankl.EightFaces
