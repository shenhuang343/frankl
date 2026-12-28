module

public import Frankl.Eleven

/-!
# Transversals, witness unions and one extra deletion

For a minimum transversal, choose a row meeting it in each singleton.
If several choices contain a common outside point, deletion of that
point yields a second count. This improves the elementary cube bound.
-/
@[expose] public section
namespace Frankl.Transversal
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {V T : Finset α}

def Cover (P : Finset (Finset α)) (T : Finset α) :=
  ∀ X ∈ P, X ≠ ∅ → ∃ i ∈ X, i ∈ T

def Least (P : Finset (Finset α)) (T : Finset α) :=
  Cover P T ∧ ∀ U, Cover P U → #T ≤ #U

def Private (P : Finset (Finset α)) (T : Finset α) (w : α → Finset α) :=
  ∀ i ∈ T, w i ∈ P ∧ i ∈ w i ∧ ∀ j ∈ T, j ∈ w i → j = i

theorem choose_least (sub : P ⊆ V.powerset) : ∃ T ⊆ V, Least P T := by
  classical
  have all : Cover P V := by
    intro X hx ne
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp ne
    exact ⟨i,hi,mem_powerset.mp (sub hx) hi⟩
  let S := V.powerset.filter (Cover P)
  have hv : V ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),all⟩
  obtain ⟨T,ht,small⟩ := exists_min_image S card ⟨V,hv⟩
  obtain ⟨st,ct⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp st,ct,fun U hu => ?_⟩
  have cover : Cover P (U ∩ V) := by
    intro X hx ne
    obtain ⟨i,hi,iu⟩ := hu X hx ne
    exact ⟨i,hi,mem_inter.mpr ⟨iu,mem_powerset.mp (sub hx) hi⟩⟩
  have mem : U ∩ V ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,cover⟩
  exact (small _ mem).trans (card_le_card inter_subset_left)

lemma witnesses (h : Least P T) : ∃ w, Private P T w := by
  classical
  have one (i : α) : ∃ X, i ∈ T → X ∈ P ∧ i ∈ X ∧ ∀ j ∈ T, j ∈ X → j = i := by
    by_cases hi : i ∈ T
    · have nc : ¬Cover P (T.erase i) := fun c => (card_erase_lt_of_mem hi).not_ge (h.2 _ c)
      unfold Cover at nc
      push Not at nc
      obtain ⟨X,hx,ne,out⟩ := nc
      have eq (j) (hj : j ∈ T) (hjx : j ∈ X) : j = i :=
        by_contra fun n => out j hjx (mem_erase.mpr ⟨n,hj⟩)
      obtain ⟨j,hjx,hjt⟩ := h.1 X hx ne.ne_empty
      exact ⟨X,fun _ => ⟨hx,eq j hjt hjx ▸ hjx,eq⟩⟩
    exact ⟨∅,fun h' => (hi h').elim⟩
  choose w hw using one
  exact ⟨w,hw⟩

variable {w : α → Finset α}

lemma union_mem (hp : Joined P) (hw : Private P T w) {A : Finset α}
    (sub : A ⊆ T) (ne : A.Nonempty) : A.biUnion w ∈ P := by
  induction A using Finset.induction_on with
  | empty => simp at ne
  | @insert i A hi ih =>
    rw [biUnion_insert]
    have iw := (hw i (sub (mem_insert_self i A))).1
    by_cases hA : A.Nonempty
    · exact hp _ iw _ (ih ((subset_insert i A).trans sub) hA)
    · rw [not_nonempty_iff_eq_empty.mp hA]
      simpa using iw

lemma trace (hw : Private P T w) {A : Finset α} (sub : A ⊆ T) :
    (A.biUnion w) ∩ T = A := by
  ext j
  constructor
  · intro hj
    obtain ⟨hb,jt⟩ := mem_inter.mp hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hb
    exact ((hw i (sub hi)).2.2 j jt hj).symm ▸ hi
  · exact fun hj => mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨j,hj,(hw j (sub hj)).2.1⟩,sub hj⟩

lemma injective (hw : Private P T w) :
    Set.InjOn (fun A : Finset α => A.biUnion w) ↑T.powerset := by
  intro A ha B hb eq
  exact (trace hw (mem_powerset.mp ha)).symm.trans
    ((congrArg (· ∩ T) eq).trans (trace hw (mem_powerset.mp hb)))

theorem cube (hp : Joined P) (h : Least P T) : 2 ^ #T ≤ #P + 1 := by
  obtain ⟨w,hw⟩ := witnesses h
  have maps : Set.MapsTo (fun A : Finset α => A.biUnion w) ↑T.powerset ↑(insert ∅ P) := by
    intro A ha
    by_cases ne : A.Nonempty
    · exact mem_insert_of_mem (union_mem hp hw (mem_powerset.mp ha) ne)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have bound := card_le_card_of_injOn _ maps (injective hw)
  rw [card_powerset] at bound
  exact bound.trans (card_insert_le _ _)


/-- A point used by many witnesses belongs to many distinct union rows. -/
lemma containing (hp : Joined P) (hw : Private P T w) (e : α) :
    2 ^ #T ≤ #{X ∈ P | e ∈ X} + 2 ^ #{i ∈ T | e ∉ w i} := by
  let D := T.filter fun i => e ∉ w i
  let S := T.powerset \ D.powerset
  have sub : S ⊆ T.powerset := sdiff_subset
  have maps : Set.MapsTo (fun A : Finset α => A.biUnion w) ↑S ↑{X ∈ P | e ∈ X} := by
    intro A ha
    have st := mem_powerset.mp (sub ha)
    have nd : ¬A ⊆ D := fun inc => (mem_sdiff.mp ha).2 (mem_powerset.mpr inc)
    obtain ⟨i,hi,miss⟩ := not_subset.mp nd
    have hit : e ∈ w i := by_contra fun h => miss (mem_filter.mpr ⟨st hi,h⟩)
    exact mem_filter.mpr ⟨union_mem hp hw st ⟨i,hi⟩,mem_biUnion.mpr ⟨i,hi,hit⟩⟩
  have bound := card_le_card_of_injOn _ maps ((injective hw).mono (show ↑S ⊆ ↑T.powerset from sub))
  have hD : D ⊆ T := filter_subset _ _
  have count : #S + #D.powerset = #T.powerset :=
    card_sdiff_add_card_eq_card (powerset_mono.mpr hD)
  rw [card_powerset,card_powerset] at count
  rw [← count]
  exact Nat.add_le_add_right bound _

lemma deleting (hp : Joined P) (sub : P ⊆ V.powerset) (h : Least P T) (e : α) :
    2 ^ (#T-1) ≤ #{X ∈ P | e ∉ X} + 1 := by
  let Q := P.filter fun X => e ∉ X
  have keep : Joined Q := by
    intro X hx Y hy
    obtain ⟨px,ox⟩ := mem_filter.mp hx
    obtain ⟨py,oy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hp _ px _ py,by simp [ox,oy]⟩
  have sv : Q ⊆ V.powerset := (filter_subset _ P).trans sub
  obtain ⟨R,_,hr⟩ := choose_least sv
  have cov : Cover P (insert e R) := by
    intro X hx ne
    by_cases he : e ∈ X
    · exact ⟨e,he,mem_insert_self _ _⟩
    obtain ⟨i,hi,ir⟩ := hr.1 X (mem_filter.mpr ⟨hx,he⟩) ne
    exact ⟨i,hi,mem_insert_of_mem ir⟩
  have size := (h.2 _ cov).trans (card_insert_le _ _)
  exact (Nat.pow_le_pow_right (by decide : 2 > 0)
    (by omega : #T-1 ≤ #R)).trans (cube keep hr)

/-- An overlap of order k improves the cube bound by
    2^(|T|-1) - 2^(|T|-k). -/
theorem overlap (hp : Joined P) (sub : P ⊆ V.powerset) (h : Least P T)
    (hw : Private P T w) {e : α} {k : ℕ} (big : k ≤ #{i ∈ T | e ∈ w i}) :
    2 ^ #T + 2 ^ (#T-1) ≤ #P + 1 + 2 ^ (#T-k) := by
  have parts := card_filter_add_card_filter_not (s := T) (fun i => e ∈ w i)
  have rows := card_filter_add_card_filter_not (s := P) (fun X => e ∈ X)
  have bound := Nat.pow_le_pow_right (by decide : 2 > 0)
    (by omega : #{i ∈ T | e ∉ w i} ≤ #T-k)
  have h₁ := containing hp hw e
  have h₂ := deleting hp sub h e
  omega

lemma incident (sub : P ⊆ V.powerset) (st : T ⊆ V) (hw : Private P T w)
    {k b : ℕ} (large : ∀ X ∈ P, X ≠ ∅ → b+1 ≤ #X) (num : (#V-#T)*k < #T*b) :
    ∃ e ∈ V \ T, k+1 ≤ #{i ∈ T | e ∈ w i} := by
  have low (i) (hi : i ∈ T) : b ≤ #{e ∈ V \ T | e ∈ w i} := by
    obtain ⟨mem,self,unq⟩ := hw i hi
    have ne : w i ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨i,self⟩
    have inc : (w i).erase i ⊆ {e ∈ V \ T | e ∈ w i} := by
      intro e he
      obtain ⟨neq,ey⟩ := mem_erase.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powerset.mp (sub mem) ey,
        fun et => neq (unq e et ey)⟩,ey⟩
    have c := card_le_card inc
    rw [card_erase_of_mem self] at c
    have := large _ mem ne
    omega
  by_contra! no
  have lo := sum_le_sum low
  have up : (∑ e ∈ V \ T, #{i ∈ T | e ∈ w i}) ≤ ∑ _ ∈ V \ T, k :=
    sum_le_sum (fun e he => Nat.le_of_lt_succ (no e he))
  rw [sum_const,smul_eq_mul] at lo up
  rw [card_sdiff_of_subset st] at up
  simp only [card_filter] at lo up
  rw [sum_comm] at lo
  exact num.not_ge (lo.trans up)

theorem twenty_one (hp : Joined P) (sub : P ⊆ V.powerset) (st : T ⊆ V)
    (h : Least P T) (large : ∀ X ∈ P, X ≠ ∅ → 3 ≤ #X)
    (v : #V = 21) (t : #T = 11) : 2815 ≤ #P := by
  obtain ⟨w,hw⟩ := witnesses h
  obtain ⟨e,_,big⟩ := incident (k := 2) (b := 2) sub st hw large (by rw [v,t]; decide)
  have count := overlap hp sub h hw big
  rw [t] at count
  norm_num at count
  omega


def internal (F : Finset (Finset α)) (V : Finset α) :=
  F.filter fun X => X ⊆ V

lemma internal_joined (h : Joined P) (V : Finset α) : Joined (internal P V) := by
  intro A ha B hb
  exact mem_filter.mpr ⟨h _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,
    union_subset (mem_filter.mp ha).2 (mem_filter.mp hb).2⟩

lemma avoid (c : Cover (internal P V) T) : Eleven.Free P (V \ T) := by
  intro X hx inside
  by_contra ne
  obtain ⟨i,hi,both⟩ := c X (mem_filter.mpr ⟨hx,inside.trans sdiff_subset⟩) ne
  exact (mem_sdiff.mp (inside hi)).2 both

/-- The only input on small members is that all nonempty members
have at least three elements. No small-column certificate is used. -/
theorem half_after_twenty (hp : Joined P)
    (large : ∀ X ∈ P, X ≠ ∅ → 3 ≤ #X) (size : #P ≤ 2814)
    (v : 21 ≤ #V) : ∃ A ⊆ V, #V ≤ 2 * #A ∧ Eleven.Free P A := by
  let Q := internal P V
  have closed : Joined Q := internal_joined hp V
  have sub : Q ⊆ V.powerset := fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  have incl : Q ⊆ P := filter_subset _ _
  have small := (card_le_card incl).trans size
  obtain ⟨T,st,ht⟩ := choose_least sub
  refine ⟨V \ T,sdiff_subset,?_,avoid ht.1⟩
  have lim : #T ≤ 11 := by
    by_contra! bad
    have bound := (Nat.pow_le_pow_right (by decide : 2 > 0)
      (show 12 ≤ #T from bad)).trans (cube closed ht)
    norm_num at bound
    omega
  rw [card_sdiff_of_subset st]
  by_contra bad
  have v' : #V = 21 := by omega
  have t' : #T = 11 := by omega
  have heavy := twenty_one closed sub st ht (fun X h => large X (incl h)) v' t'
  omega

/-- Combine odd orders with the general bound. -/
theorem half_of_odd (hp : Joined P) (large : ∀ X ∈ P, X ≠ ∅ → 3 ≤ #X) (size : #P ≤ 2814)
    (odd : ∀ S ⊆ V, #S ≤ 19 → #S % 2 = 1 →
      ∃ A ⊆ S, #S ≤ 2 * #A ∧ Eleven.Free P A) :
    ∃ A ⊆ V, #V ≤ 2 * #A ∧ Eleven.Free P A := by
  by_cases big : 21 ≤ #V
  · exact half_after_twenty hp large size big
  by_cases pos : 0 < #V
  · by_cases o : #V % 2 = 1
    · exact odd V (Subset.refl _) (by omega) o
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have er := card_erase_of_mem hx
    obtain ⟨A,sa,sz,free⟩ := odd _ (erase_subset x V) (by omega) (by omega)
    exact ⟨A,sa.trans (erase_subset x V),by omega,free⟩
  exact ⟨∅,empty_subset _,by omega,fun _ _ s => Subset.antisymm s (empty_subset _)⟩

end Frankl.Transversal
