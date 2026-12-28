module
public import Frankl.RankLoss

/-!
# Eleven columns from seven

The proof takes as input the existence of five free points in each
seven-set. It works with finite union-closed families of arbitrary size.
-/
@[expose] public section
namespace Frankl.Eleven
open Finset LocalWeights MissingRow EightFaces RankLoss

variable {α : Type*} [DecidableEq α] {V S : Finset α} {P H : Finset (Finset α)}

def Free (P : Finset (Finset α)) (T : Finset α) := ∀ A ∈ P, A ⊆ T → A = ∅

def Seven (P : Finset (Finset α)) (S : Finset α) :=
  ∀ Y ⊆ S, #Y = 7 → ∃ T ⊆ Y, #T = 5 ∧ Free P T

def Hits (P : Finset (Finset α)) (S : Finset α) :=
  ∀ B ⊆ S, #B = 6 → ∃ A ∈ P, A ⊆ B ∧ A ≠ ∅

lemma cross (seven : Seven P S) (hits : Hits P S) (sub : V ⊆ S) (v : #V = 8) :
    Across P V := by
  apply across_of_free v
  · intro j hj
    exact seven _ ((erase_subset j V).trans sub) (by rw [card_erase_of_mem hj,v])
  · exact fun B hb => hits B (hb.trans sub)

lemma required (hp : Joined P) (seven : Seven P S) (hits : Hits P S)
    (k : ℕ) (ge : 8 ≤ k) : S.powersetCard k ⊆ P := by
  intro Y hy
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hy
  by_contra out
  obtain ⟨j,hj,avoid⟩ := missing_point hp out (card_pos.mp (by omega))
  obtain ⟨V,mem⟩ := powersetCard_nonempty.mpr
    (show 7 ≤ #(Y.erase j) by rw [card_erase_of_mem hj]; omega)
  obtain ⟨hv,v⟩ := mem_powersetCard.mp mem
  obtain ⟨T,ht,t,free⟩ := seven _ ((hv.trans (erase_subset _ _)).trans sub) v
  have subT := ht.trans hv
  have nj : j ∉ T := fun h => notMem_erase j Y (subT h)
  have incl : insert j T ⊆ Y := insert_subset hj (subT.trans (erase_subset j Y))
  obtain ⟨A,ha,suba,ne⟩ := hits _ (incl.trans sub) (by rw [card_insert_of_notMem nj,t])
  apply ne
  apply free A ha
  intro x hx
  rcases mem_insert.mp (suba hx) with eq | hin
  · exact (avoid A ha (suba.trans incl) (eq ▸ hx)).elim
  · exact hin

lemma local_test (h : Stable P H) (ac : Across P V) (v : #V = 8) (hv : V ∈ P) :
    5544*d H V 6 + 41580*d H V 7 + 443520*d H V 8 ≤
      3696*d H V 0 + 4158*d H V 1 + 4620*d H V 2 +
      4950*d H V 3 + 4752*d H V 4 + 2772*d H V 5 := by
  by_cases yes : V ∈ H
  · have top : d H V 8 = 0 := by
      have eq : V.powersetCard 8 = {V} := v ▸ powersetCard_self V
      simp [d,eq,yes]
    have a := lower_ranks h.1 V 1 6 (by decide) (by decide)
    have b := lower_ranks h.1 V 2 6 (by decide) (by decide)
    have c := lower_ranks h.1 V 3 6 (by decide) (by decide)
    have e := lower_ranks h.1 V 4 6 (by decide) (by decide)
    have f := lower_ranks h.1 V 5 6 (by decide) (by decide)
    norm_num [v,Nat.choose] at a b c e f
    have result := present_test h ac v (d H V 7) (2*d H V 6)
      (d H V 1) (d H V 2) (d H V 3) (d H V 4) (d H V 5)
      (coatom H V 7 v).symm (ordered H V v).symm (singletons H V)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · simp only [full_loss h yes hv, v]
    decide

lemma sum_count (H : Finset (Finset α)) (size : #S = 11) (i : ℕ) (le : i ≤ 8) :
    ∑ V ∈ S.powersetCard 8, d H V i = d H S i * (11-i).choose (8-i) := by
  rw [double_count H S i 8 le,size]

theorem rank_test (hp : Joined P) (seven : Seven P S) (hits : Hits P S)
    (size : #S = 11) (h : Stable P H) :
    d H S 6 + 3*d H S 7 + 5*d H S 8 + 7*d H S 9 + 9*d H S 10 + 11*d H S 11 ≤
    11*d H S 0 + 9*d H S 1 + 7*d H S 2 + 5*d H S 3 + 3*d H S 4 + d H S 5 := by
  have req := required hp seven hits
  have localBound (V : Finset α) (hv : V ∈ S.powersetCard 8) :=
    local_test h (cross seven hits (mem_powersetCard.mp hv).1 (mem_powersetCard.mp hv).2)
      (mem_powersetCard.mp hv).2 (req 8 (by decide) hv)
  have total := sum_le_sum localBound
  simp only [sum_add_distrib, ← mul_sum] at total
  rw [sum_count H size 0 (by decide),sum_count H size 1 (by decide),
    sum_count H size 2 (by decide),sum_count H size 3 (by decide),
    sum_count H size 4 (by decide),sum_count H size 5 (by decide),
    sum_count H size 6 (by decide),sum_count H size 7 (by decide),
    sum_count H size 8 (by decide)] at total
  have a := top_ranks h S 8 9 (by decide) (req 9 (by decide))
  have b := top_ranks h S 8 10 (by decide) (req 10 (by decide))
  have c := top_ranks h S 8 11 (by decide) (req 11 (by decide))
  norm_num [size,Nat.choose] at a b c total
  omega

def score (X : Finset α) := 2*(#X : ℤ)-11

lemma rank_sum (H : Finset (Finset α)) (size : #S = 11) :
    ∑ X ∈ S.powerset \ H, score X =
      ∑ r ∈ range 12, (d H S r : ℤ)*(2*(r : ℤ)-11) := by
  have each (X) (hX : X ∈ S.powerset \ H) : #X ∈ range 12 := by
    have := card_le_card (mem_powerset.mp (mem_sdiff.mp hX).1)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := card) each score]
  refine sum_congr rfl fun r _ => ?_
  have eq : ((S.powerset \ H).filter fun X => #X = r) = S.powersetCard r \ H := by
    ext X
    simp [and_right_comm]
  rw [eq]
  calc
    _ = ∑ _X ∈ S.powersetCard r \ H, (2*(r : ℤ)-11) := by
      refine sum_congr rfl fun X hx => ?_
      rw [score,(mem_powersetCard.mp (mem_sdiff.mp hx).1).2]
    _ = _ := by simp [d,mul_sub]

lemma cube (size : #S = 11) : ∑ X ∈ S.powerset, score X = 0 := by
  have eq := rank_sum ∅ size
  rw [sdiff_empty] at eq
  rw [eq]
  norm_num [sum_range_succ,d,card_powersetCard,size,Nat.choose]

lemma unit_score (size : #S = 11) {X : Finset α} (hx : X ⊆ S) :
    charge S (fun _ => 1) X = score X := by
  have eq : S.filter (fun i => i ∈ X) = X := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hi => hx hi
  simp only [charge,score,one_mul,sum_sub_distrib,← mul_sum,sum_boole,
    eq,sum_const,nsmul_eq_mul,mul_one,size]
  norm_num

theorem group_score (hp : Joined P) (seven : Seven P S) (hits : Hits P S)
    (size : #S = 11) (sub : H ⊆ S.powerset) (h : Stable P H) :
    0 ≤ ∑ X ∈ H, charge S (fun _ => 1) X := by
  have bound := rank_test hp seven hits size h
  have cost : ∑ X ∈ S.powerset \ H, score X ≤ 0 := by
    rw [rank_sum H size]
    norm_num [sum_range_succ]
    omega
  have eq := sum_sdiff (f := score) sub
  rw [cube size] at eq
  have same : ∑ X ∈ H, charge S (fun _ => 1) X = ∑ X ∈ H, score X :=
    sum_congr rfl fun _ hx => unit_score size (mem_powerset.mp (sub hx))
  rw [same]
  omega

theorem frequent_if_no_free_six (hp : Joined P) (seven : Seven P S) (hits : Hits P S)
    (size : #S = 11) :
    ∃ i ∈ S, #P ≤ 2 * #(P.filter fun X => i ∈ X) := by
  let Q := P.filter fun X => X ⊆ S
  have closed : Joined Q := by
    intro X hx Y hy
    obtain ⟨hX,sX⟩ := mem_filter.mp hx
    obtain ⟨hY,sY⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hp _ hX _ hY,union_subset sX sY⟩
  have sub : Q ⊆ S.powerset :=
    fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  have sev : Seven Q S := by
    intro V hv v
    obtain ⟨T,ht,t,free⟩ := seven V hv v
    exact ⟨T,ht,t,fun A ha => free A (mem_filter.mp ha).1⟩
  have hit : Hits Q S := by
    intro B hb b
    obtain ⟨A,ha,sa,ne⟩ := hits B hb b
    exact ⟨A,mem_filter.mpr ⟨ha,sa.trans hb⟩,sa,ne⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #S by omega)
  exact frequent (w := fun _ => 1) hp (filter_subset _ _) sub
    (fun _ _ => by decide) ⟨j,hj,by decide⟩
    (fun _ hs => group_score closed sev hit size hs)

theorem six_free (hp : Joined P) (seven : Seven P S) (size : #S = 11)
    (strict : ∀ i ∈ S, 2 * #(P.filter fun X => i ∈ X) < #P) :
    ∃ T ⊆ S, #T = 6 ∧ Free P T := by
  by_contra none
  have hits : Hits P S := by
    intro B hb b
    by_contra! no
    exact none ⟨B,hb,b,fun A ha haB => no A ha haB⟩
  obtain ⟨i,hi,big⟩ := frequent_if_no_free_six hp seven hits size
  exact (strict i hi).not_ge big

end Frankl.Eleven
