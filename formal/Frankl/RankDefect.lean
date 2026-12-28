module

public import Frankl.LabelExtension

/-!
# Rank bounds with uncovered incidences

A partial matching costs at most one unit per uncovered hole in the tail.
The same error can be carried through all the higher ranks.
-/
@[expose] public section
namespace Frankl.RankDefect
open Finset LocalWeights RankBoundary UpperRanks StoppedFibre RankMatching Labelled

variable {α : Type*} [DecidableEq α] {P H W : CubeFamily α}
variable {V : Finset α} {r : α → Finset α} {T : Finset ↥(RankMatching.holes V H)}

def misses (W : CubeFamily α) (T : Finset ↥(RankMatching.holes V H)) :=
  #(RankMatching.holes V W \ T.image Subtype.val)

lemma monotone {U : CubeFamily α} (sub : W ⊆ U) (T : Finset ↥(RankMatching.holes V H)) :
    misses W T ≤ misses U T := by
  apply card_le_card
  apply sdiff_subset_sdiff_left
  intro a ha
  exact mem_sigma.mpr ⟨sub (mem_sigma.mp ha).1,(mem_sigma.mp ha).2⟩

lemma holes_bound (h : H ⊆ V.powerset) (st : Stable P H)
    (a : ∀ p ∈ T, CanAsk P r p) (up : Upper H W) :
    #(RankMatching.holes V W) ≤ #(targets W) + misses W T := by
  let L := RankMatching.holes V W
  let S := T.filter fun p => p.val.1 ∈ W
  have inj : Function.Injective (fun p : ↥(RankMatching.holes V H) => p.val) :=
    Subtype.val_injective
  have e : L ∩ T.image Subtype.val = S.image Subtype.val := by
    ext b
    constructor
    · intro hb
      obtain ⟨v,u⟩ := mem_inter.mp hb
      obtain ⟨p,t,rfl⟩ := mem_image.mp u
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨t,(mem_sigma.mp v).1⟩,rfl⟩
    intro hb
    obtain ⟨p,t,rfl⟩ := mem_image.mp hb
    obtain ⟨v,w⟩ := mem_filter.mp t
    exact mem_inter.mpr ⟨mem_sigma.mpr ⟨w,(mem_sigma.mp p.property).2⟩,
      mem_image_of_mem _ v⟩
  have sub : S.biUnion choices ⊆ targets W := by
    intro b hb
    obtain ⟨p,t,u⟩ := mem_biUnion.mp hb
    obtain ⟨x,le,i,_⟩ := (fits p b).mp u
    have w := (mem_filter.mp t).2
    exact (target_iff _).mpr ⟨up.2 _ w _ x le,_,w,le,i⟩
  have le := (hall_extended h st S (fun p x => a p (mem_filter.mp x).1)).trans
    (card_le_card sub)
  have q := card_sdiff_add_card_inter L (T.image Subtype.val)
  rw [e,card_image_of_injective _ inj] at q
  unfold misses
  change #L ≤ #(targets W) + #(L \ T.image Subtype.val)
  omega

theorem exits_bound (h : H ⊆ V.powerset) (st : Stable P H)
    (a : ∀ p ∈ T, CanAsk P r p) (up : Upper H W) :
    (∑ X ∈ W, (#(RankBoundary.forced W X):ℤ)) ≤
      (∑ X ∈ W, bill V X) + misses W T := by
  have e : (#(targets W):ℤ) - #(RankMatching.holes V W) =
      (∑ X ∈ W, bill V X) - ∑ X ∈ W, (#(RankBoundary.forced W X):ℤ) := by
    rw [targets,RankMatching.holes,card_sigma,card_sigma,Nat.cast_sum,Nat.cast_sum,
      ← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro X hx
    have b := card_sdiff_add_card_eq_card (mem_powerset.mp (h (up.1 hx)))
    have c := card_sdiff_add_card_eq_card (show RankBoundary.forced W X ⊆ X from filter_subset _ _)
    unfold bill
    omega
  have := holes_bound h st a up
  omega

lemma rank_bound (h : H ⊆ V.powerset) (st : Stable P H)
    (a : ∀ p ∈ T, CanAsk P r p) (j : ℕ) :
    (j:ℤ)*RankBoundary.level H j ≤ cost (RankBoundary.level H) #V j + misses (tail H j) T := by
  have up : Upper H (tail H j) := by
    refine ⟨filter_subset _ _,?_⟩
    intro Y y X x u
    exact mem_filter.mpr ⟨x,(mem_filter.mp y).2.trans (card_le_card u)⟩
  have b := exits_bound h st a up
  have sub : {X ∈ H | #X = j} ⊆ tail H j := by
    intro X hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.ge⟩
  have z := sum_le_sum_of_subset_of_nonneg
    (f:=fun X => (#(RankBoundary.forced (tail H j) X):ℤ))
    sub (fun _ _ _ => Int.natCast_nonneg _)
  unfold cost mass
  rw [rank_split h]
  refine le_trans (le_of_eq ?_) (z.trans b)
  calc
    _ = ∑ _X ∈ {X ∈ H | #X = j}, (j:ℤ) := by simp [RankBoundary.level,mul_comm]
    _ = _ := by
      refine sum_congr rfl fun X x => ?_
      have e := (mem_filter.mp x).2
      rw [first_layer e,e]

lemma compare_add {s j : ℕ} {f : ℕ → ℤ} {m : ℤ} (h : j ≤ s) (lo : 0 ≤ m)
    (test : ∀ k, j ≤ k → k ≤ s → (k:ℤ)*f k ≤ cost f s k + m) :
    (j * cube s j)*mass f s j ≤ mass (cube s) s j * (cost f s j + m) := by
  by_cases last : j = s
  · subst j
    refine (compare_tail h (f:=f) ?_).trans (mul_le_mul_of_nonneg_left (by omega) ?_)
    · intro k b c
      have e : k = s := by omega
      rw [e]
      simp [cost,mass,coeff]; apply le_of_eq; ring
    exact sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hx : j < s := by omega
  have next := compare_add (j:=j+1) (f:=f) hx lo
    (fun k b c => test k (by omega) c)
  rw [Nat.cast_add,Nat.cast_one,next_coeff h] at next
  rw [peel f h,peel (cube s) h]
  exact step (by omega : 0 < (s:ℤ)-j) (Int.natCast_nonneg _)
    (test _ le_rfl h) next (cube_gap hx) (by rw [peel_cost _ h,add_assoc]; rfl)
termination_by s-j

theorem tail_bound (h : H ⊆ V.powerset) (st : Stable P H)
    (a : ∀ p ∈ T, CanAsk P r p) {j : ℕ} (hj : j ≤ #V) :
    ((j:ℤ)*↑(Nat.choose #V j))*(#(tail H j):ℤ) ≤
      (∑ l ∈ Icc j #V, (Nat.choose #V l:ℤ)) *
        ((∑ X ∈ tail H j, (2*(#X:ℤ)-#V)) + misses (tail H j) T) := by
  have b := compare_add (f:=RankBoundary.level H) hj (Int.natCast_nonneg (misses (tail H j) T))
    (fun k jk _ => (rank_bound h st a k).trans (add_le_add le_rfl
      (Int.ofNat_le.mpr (monotone (fun _ x => mem_filter.mpr
        ⟨(mem_filter.mp x).1,jk.trans (mem_filter.mp x).2⟩) T))))
  have q := rank_split h j (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at q
  unfold cost mass at b
  rw [rank_split h,q] at b
  exact b

end Frankl.RankDefect
