module
public import Frankl.EightFaces

/-!
# Counting missing sets at fixed ranks

All ranks count actual subsets. The multiset of pairs in the eight-point
test uses ordered omissions. Summing over intermediate ranks removes this
extra factor of two.
-/
@[expose] public section
namespace Frankl.RankLoss
open Finset LocalWeights MissingRow EightFaces

variable {α : Type*} [DecidableEq α] {V S : Finset α} {P H : Finset (Finset α)}

def d (H : Finset (Finset α)) (V : Finset α) (r : ℕ) :=
  #((V.powersetCard r) \ H)

lemma inside {Y : Finset α} (hy : Y ⊆ S) (r : ℕ) :
    (Y.powersetCard r) \ H = ((S.powersetCard r) \ H).filter (· ⊆ Y) := by
  ext X
  simp only [mem_sdiff, mem_powersetCard, mem_filter]
  exact ⟨fun ⟨⟨sub,hx⟩,out⟩ => ⟨⟨⟨sub.trans hy,hx⟩,out⟩,sub⟩,
    fun ⟨⟨⟨_,hx⟩,out⟩,sub⟩ => ⟨⟨sub,hx⟩,out⟩⟩

theorem double_count (H : Finset (Finset α)) (S : Finset α) (r k : ℕ)
    (le : r ≤ k) :
    ∑ Y ∈ S.powersetCard k, d H Y r = d H S r * (#S-r).choose (k-r) := by
  calc
    _ = ∑ Y ∈ S.powersetCard k, ∑ X ∈ S.powersetCard r \ H,
        if X ⊆ Y then 1 else (0 : ℕ) := by
      refine sum_congr rfl fun Y hY => ?_
      unfold d
      rw [inside (mem_powersetCard.mp hY).1, card_filter]
    _ = ∑ _X ∈ S.powersetCard r \ H, (#S-r).choose (k-r) := by
      rw [sum_comm]
      refine sum_congr rfl fun X hX => ?_
      obtain ⟨sub,size⟩ := mem_powersetCard.mp (mem_sdiff.mp hX).1
      rw [← card_filter, card_filter_powersetCard_subset X S k sub (size.le.trans le),size]
    _ = _ := by simp [d]

lemma single_loss (h : Joined H) (out : V ∉ H) (v : 0 < #V)
    (r : ℕ) (pos : 1 ≤ r) : (#V-1).choose (r-1) ≤ d H V r := by
  obtain ⟨j,hj,miss⟩ := missing_point h out (card_pos.mp v)
  have eq := card_filter_powersetCard_subset {j} V r
    (singleton_subset_iff.mpr hj) (by simpa using pos)
  rw [card_singleton] at eq
  rw [← eq]
  apply card_le_card
  intro X hx
  obtain ⟨xs,hit⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨xs,fun yes => miss X yes (mem_powersetCard.mp xs).1
    (singleton_subset_iff.mp hit)⟩

lemma full_loss (h : Stable P H) (out : V ∉ H) (required : V ∈ P) (r : ℕ) :
    d H V r = (#V).choose r := by
  have sub : V.powersetCard r \ H = V.powersetCard r := by
    refine Subset.antisymm sdiff_subset ?_
    intro X hx
    refine mem_sdiff.mpr ⟨hx,fun yes => out ?_⟩
    have x := h.2 X yes V required
    rwa [union_eq_right.mpr (mem_powersetCard.mp hx).1] at x
  rw [d,sub,card_powersetCard]

lemma sum_loss (H : Finset (Finset α)) (S : Finset α) (r k u : ℕ)
    (le : r ≤ k)
    (bound : ∀ V ∈ S.powersetCard k, V ∉ H → u ≤ d H V r) :
    d H S k * u ≤ d H S r * (#S-r).choose (k-r) := by
  rw [← double_count H S r k le]
  calc
    _ = ∑ _V ∈ S.powersetCard k \ H, u := by simp [d]
    _ ≤ ∑ V ∈ S.powersetCard k \ H, d H V r :=
      sum_le_sum fun V hv => bound V (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _

theorem lower_ranks (h : Joined H) (S : Finset α) (r k : ℕ) (pos : 1 ≤ r) (le : r ≤ k) :
    d H S k * (k-1).choose (r-1) ≤ d H S r * (#S-r).choose (k-r) := by
  refine sum_loss H S r k _ le fun V hV hy => ?_
  have size := (mem_powersetCard.mp hV).2
  rw [← size]
  exact single_loss h hy (by omega) r pos

theorem top_ranks (h : Stable P H) (S : Finset α) (r k : ℕ) (le : r ≤ k)
    (required : S.powersetCard k ⊆ P) :
    d H S k * k.choose r ≤ d H S r * (#S-r).choose (k-r) := by
  refine sum_loss H S r k _ le fun V hV hy => ?_
  rw [full_loss h hy (required hV), (mem_powersetCard.mp hV).2]

lemma erase_sum (S : Finset α) (k : ℕ) (hs : #S = k+1) (f : Finset α → ℕ) :
    ∑ i ∈ S, f (S.erase i) = ∑ V ∈ S.powersetCard k, f V := by
  refine sum_bij (fun i _ => S.erase i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hi,hs]; omega⟩
  · intro i hi j _ eq
    by_contra ne
    have hx : i ∈ S.erase j := mem_erase.mpr ⟨ne,hi⟩
    rw [← eq] at hx
    exact notMem_erase _ _ hx
  · intro V hV
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hV
    obtain ⟨i,eq⟩ := card_eq_one.mp (show #(S \ V) = 1 by
      rw [card_sdiff_of_subset sub,hs,size]; omega)
    have hi : i ∈ S \ V := by rw [eq]; simp
    refine ⟨i,(mem_sdiff.mp hi).1,?_⟩
    rw [← sdiff_singleton_eq_erase, ← eq, Finset.sdiff_sdiff_eq_self sub]

lemma coatom (H : Finset (Finset α)) (S : Finset α) (k : ℕ) (hs : #S = k+1) :
    #(absent H S) = d H S k := by
  unfold absent d
  rw [card_filter, erase_sum S k hs (fun V => if V ∉ H then 1 else 0),
    ← card_filter]
  congr 1
  ext X
  simp

lemma singletons (H : Finset (Finset α)) (V : Finset α) :
    d H V 1 = #(V.filter fun i => {i} ∉ H) := by
  have eq : V.powersetCard 1 \ H = (V.filter fun i => {i} ∉ H).image singleton := by
    ext X
    simp only [mem_sdiff, mem_powersetCard, mem_image, mem_filter, card_eq_one]
    constructor
    · rintro ⟨⟨sub,⟨i,rfl⟩⟩,miss⟩
      exact ⟨i,⟨singleton_subset_iff.mp sub,miss⟩,rfl⟩
    · rintro ⟨i,⟨hi,miss⟩,rfl⟩
      exact ⟨⟨singleton_subset_iff.mpr hi,⟨i,rfl⟩⟩,miss⟩
  rw [d,eq,card_image_of_injOn]
  exact fun i _ j _ hij => singleton_inj.mp hij

lemma ordered (H : Finset (Finset α)) (V : Finset α) (v : #V = 8) :
    #(pairs H V) = 2 * d H V 6 := by
  unfold pairs
  rw [card_filter, sum_product]
  calc
    _ = ∑ i ∈ V, d H (V.erase i) 6 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← coatom H _ _ (by rw [card_erase_of_mem hi,v])]
      unfold absent
      rw [← card_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_erase,ne_comm (a:=i)]
      tauto
    _ = _ := by
      rw [erase_sum V 7 v (fun Y => d H Y 6),double_count _ _ _ _ (by decide),v,mul_comm]
      rfl

end Frankl.RankLoss
