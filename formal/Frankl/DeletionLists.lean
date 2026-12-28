module

public import Frankl.ShatteredPairs

/-!
# Deleting rows from several disjoint initial segments

Each list consists of rows through one common mark. An unprotected
column may be absent only on one list. Its degree gap must cover the
number of rows selected there.
-/
@[expose] public section
namespace Frankl.DeletionLists
open Finset WeakBias LocalWeights JointRow EdgeSignature

variable {α ι : Type*} [DecidableEq α] {G A P : Finset (Finset α)} {y : α}
  {K : Finset ι} {L : ι → Finset (Finset α)} {c : ι → ℕ} {d s : ℕ}

theorem cut_closed (hc : Joined G) (first : Earlier A (Marked G y)) : Joined (G \ A) := by
  intro X hx Y hy
  obtain ⟨gx,nx⟩ := mem_sdiff.mp hx
  obtain ⟨gy,ny⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨hc _ gx _ gy,fun a => ?_⟩
  have m := (mem_filter.mp (first.1 a)).2
  rcases mem_union.mp m with u|v
  · exact nx (first.2 _ a _ (mem_filter.mpr ⟨gx,u⟩) subset_union_left)
  exact ny (first.2 _ a _ (mem_filter.mpr ⟨gy,v⟩) subset_union_right)

omit [DecidableEq α] in
lemma chain (ab : Earlier A P) (bg : Earlier P G) : Earlier A G :=
  ⟨ab.1.trans bg.1,fun X hx Y hy sub => ab.2 X hx Y (bg.2 X (ab.1 hx) Y hy sub) sub⟩

lemma combine (down : ∀ b ∈ K, Earlier (L b) P) : Earlier (K.biUnion L) P := by
  refine ⟨biUnion_subset.mpr (fun b hb => (down _ hb).1),?_⟩
  intro X hx Y hy sub
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨b,hb,(down _ hb).2 X xb Y hy sub⟩

lemma select (down : ∀ b ∈ K, Earlier (L b) P) (dis : (↑K : Set ι).PairwiseDisjoint L)
    (room : ∀ b ∈ K, c b ≤ #(L b)) (enough : s ≤ ∑ b ∈ K, c b) :
    ∃ A, Earlier A P ∧ #A = s ∧ A ⊆ K.biUnion L ∧ ∀ b ∈ K, #(A ∩ L b) ≤ c b := by
  classical
  have one (b : ι) : ∃ Q, b ∈ K → Earlier Q (L b) ∧ #Q = c b := by
    by_cases t : b ∈ K
    · obtain ⟨Q,eq,num⟩ := initial (room b t)
      exact ⟨Q,fun _ => ⟨eq,num⟩⟩
    exact ⟨∅,fun h => (t h).elim⟩
  choose U row using one
  have un : Earlier (K.biUnion U) P :=
    combine (fun b hb => chain (row b hb).1 (down b hb))
  have sub (b) (hb : b ∈ K) : U b ⊆ L b := (row b hb).1.1
  have oneList (b) (hb : b ∈ K) (e) (he : e ∈ K)
      (X) (x : X ∈ U e) (xl : X ∈ L b) : e = b :=
    pairwiseDisjoint_iff.mp dis he hb ⟨X,mem_inter.mpr ⟨sub e he x,xl⟩⟩
  have ud : (↑K : Set ι).PairwiseDisjoint U := by
    apply pairwiseDisjoint_iff.mpr
    intro i hi j hj p
    obtain ⟨X,hx⟩ := p
    exact oneList j hj i hi X (mem_inter.mp hx).1 (sub j hj (mem_inter.mp hx).2)
  have num : #(K.biUnion U) = ∑ b ∈ K, c b := by
    rw [card_biUnion ud]
    exact sum_congr rfl (fun b hb => (row b hb).2)
  obtain ⟨A,h,k⟩ := initial (enough.trans num.ge)
  refine ⟨A,chain h un,k,?_,?_⟩
  · intro X hx
    obtain ⟨b,hb,x⟩ := mem_biUnion.mp (h.1 hx)
    exact mem_biUnion.mpr ⟨b,hb,sub b hb x⟩
  intro b hb
  rw [← (row b hb).2]
  apply card_le_card
  intro X hx
  obtain ⟨xa,xl⟩ := mem_inter.mp hx
  obtain ⟨e,he,x⟩ := mem_biUnion.mp (h.1 xa)
  exact oneList b hb e he X x xl ▸ x

theorem obstruction (hc : Joined G) (minG : Smaller G) (size : #G = 2*d + s + 1)
    (pos : 1 ≤ d) (sp : 1 ≤ s)
    (down : ∀ b ∈ K, Earlier (L b) (Marked G y))
    (dis : (↑K : Set ι).PairwiseDisjoint L)
    (room : ∀ b ∈ K, c b ≤ #(L b))
    (cap : ∀ x, degree G x ≤ d+s)
    (loss : ∀ b ∈ K, ∀ X ∈ L b, ∀ x, x ∉ X → d < degree G x →
      degree G x + c b ≤ d+s ∧ ∀ Y ∈ K.biUnion L, x ∉ Y → Y ∈ L b) :
    (∑ b ∈ K, c b) < s := by
  by_contra! enough
  obtain ⟨A,h,k,sub,one⟩ := select down dis room enough
  have ag : A ⊆ G := h.1.trans (filter_subset _ _)
  have n := card_sdiff_add_card_eq_card ag
  obtain ⟨x,big⟩ := minG _ (cut_closed hc h) (by omega) (by omega)
  have charge := degree_delete ag x
  have up := cap x
  have eq : degree A x + #(A.filter (fun X => x ∉ X)) = #A :=
    card_filter_add_card_filter_not (s := A) (fun X => x ∈ X)
  obtain ⟨X,hx⟩ := card_pos.mp
    (show 0 < #(A.filter (fun X => x ∉ X)) by omega)
  obtain ⟨a,miss⟩ := mem_filter.mp hx
  obtain ⟨b,hb,u⟩ := mem_biUnion.mp (sub a)
  obtain ⟨bound,all⟩ := loss b hb X u x miss (by omega)
  have cover : {Y ∈ A | x ∉ Y} ⊆ A ∩ L b := fun Y t =>
    mem_inter.mpr ⟨(mem_filter.mp t).1,all Y (sub (mem_filter.mp t).1) (mem_filter.mp t).2⟩
  have := (card_le_card cover).trans (one b hb)
  omega

end Frankl.DeletionLists
