module

public import Frankl.EdgeSignature
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# A family with no point that shatters all its pairs

The Pajor inequality reduces the problem to counting independent sets
in a graph without isolated vertices. Use a maximum independent set and
separate the empty and full traces on its complement.
-/
@[expose] public section
namespace Frankl.ShatteredPairs
open Finset WeakBias

variable {α : Type*} [DecidableEq α] {H T : Finset (Finset α)}
  {B C V K W X Y : Finset α} {x y : α}

def Blocked (T : Finset (Finset α)) (B : Finset α) :=
  ∀ x ∈ B, ∃ y ∈ B, y ≠ x ∧ ¬ T.Shatters {x,y}

def Linked (T : Finset (Finset α)) (C : Finset α) :=
  ∀ x ∈ C, ∀ y ∈ C, y ≠ x → T.Shatters {x,y}

lemma swap : T.Shatters {x,y} → T.Shatters {y,x} := by
  intro h
  rwa [pair_comm]

lemma split (ne : B.Nonempty) (blocked : Blocked T B) :
    ∃ C ⊆ B, C.Nonempty ∧ (B \ C).Nonempty ∧
      (∀ x ∈ B \ C, ∃ y ∈ C, ¬ T.Shatters {x,y}) ∧
      (∀ x ∈ C, ∃ y ∈ B \ C, ¬ T.Shatters {x,y}) := by
  classical
  obtain ⟨z,hz⟩ := ne
  have one : ({z} : Finset α) ∈ B.powerset.filter (Linked T) :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hz),by simp [Linked]⟩
  obtain ⟨C,hc,big⟩ := exists_max_image (B.powerset.filter (Linked T)) card ⟨_,one⟩
  obtain ⟨ps,link⟩ := mem_filter.mp hc
  have cb := mem_powerset.mp ps
  have cp : C.Nonempty := card_pos.mp (by have := big _ one; rw [card_singleton] at this; omega)
  have right (x) (hx : x ∈ C) : ∃ y ∈ B \ C, ¬ T.Shatters {x,y} := by
    obtain ⟨y,yb,yx,fail⟩ := blocked _ (cb hx)
    exact ⟨y,mem_sdiff.mpr ⟨yb,fun yc => fail (link _ hx _ yc yx)⟩,fail⟩
  obtain ⟨x,hx⟩ := cp
  obtain ⟨y,hy,_⟩ := right _ hx
  refine ⟨C,cb,⟨x,hx⟩,⟨y,hy⟩,?_,right⟩
  intro w hw
  obtain ⟨wb,wc⟩ := mem_sdiff.mp hw
  by_contra! all
  have larger : Linked T (insert w C) := by
    intro a ha b hb ba
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · exact (ba rfl).elim
    · exact all _ v
    · exact swap (all _ u)
    · exact link _ u _ v ba
  have t := big _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset wb cb),larger⟩)
  rw [card_insert_of_notMem wc] at t
  omega

def atOutside (H : Finset (Finset α)) (C W : Finset α) :=
  H.filter (fun X => X \ C = W)

lemma fibre_cap (sub : ∀ X ∈ atOutside H C W, X ∩ C ⊆ Y) :
    #(atOutside H C W) ≤ 2^#Y := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun X => X ∩ C)
  · exact fun X hx => mem_powerset.mpr (sub X hx)
  intro X hx Z hz eq
  have e := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
  exact (sdiff_union_inter X C).symm.trans
    ((congrArg₂ (· ∪ ·) e eq).trans (sdiff_union_inter Z C))

lemma conflict (hx : X ∈ T.shatterer) (a : x ∈ X) (b : y ∈ X) :
    T.Shatters {x,y} :=
  Shatters.mono_right (insert_subset a (singleton_subset_iff.mpr b)) (mem_shatterer.mp hx)

lemma single_fibre (cp : C.Nonempty) (wp : (B \ C).Nonempty)
    (left : ∀ x ∈ B \ C, ∃ y ∈ C, ¬ T.Shatters {x,y})
    (right : ∀ x ∈ C, ∃ y ∈ B \ C, ¬ T.Shatters {x,y})
    (sw : W ⊆ B \ C) :
    #(atOutside T.shatterer C W) + (if W = B \ C then 2^(#C-1) else 0) ≤
      2^(#C-1) + (if W = ∅ then 2^(#C-1) else 0) + (if W = B \ C then 1 else 0) := by
  by_cases full : W = B \ C
  · subst W
    have sub (X) (hx : X ∈ atOutside T.shatterer C (B \ C)) : X ∩ C ⊆ ∅ := by
      intro x mem
      obtain ⟨sx,eq⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := mem_inter.mp mem
      obtain ⟨y,hy,fail⟩ := right _ b
      exact (fail (conflict sx a (mem_sdiff.mp (eq.symm ▸ hy : y ∈ X \ C)).1)).elim
    have cap := fibre_cap sub
    simp only [card_empty,pow_zero] at cap
    simp only [ite_true,ite_eq_right wp.ne_empty]
    omega
  rw [ite_eq_right full,ite_eq_right full,add_zero,add_zero]
  by_cases e : W = ∅
  · rw [ite_eq_left e]
    have cap := fibre_cap (H := T.shatterer) (C := C) (W := W) (Y := C)
      (fun _ _ => inter_subset_right)
    have q : (2:ℕ)^#C = 2^(#C-1)*2 := by
      simpa only [Nat.sub_add_cancel (card_pos.mpr cp)] using (pow_succ (2:ℕ) (#C-1))
    omega
  rw [ite_eq_right e,add_zero]
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp e
  obtain ⟨y,yc,fail⟩ := left _ (sw hx)
  have sub (X) (h : X ∈ atOutside T.shatterer C W) : X ∩ C ⊆ C.erase y := by
    intro z hz
    obtain ⟨sx,eq⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_inter.mp hz
    have xx := (mem_sdiff.mp (eq.symm ▸ hx : x ∈ X \ C)).1
    exact mem_erase.mpr ⟨fun t => fail (conflict sx xx (t ▸ a)),b⟩
  have := fibre_cap sub
  rwa [card_erase_of_mem yc] at this

theorem blocked_bound (sub : T ⊆ B.powerset) (ne : B.Nonempty) (blocked : Blocked T B) :
    #T ≤ 2^(#B-1)+1 := by
  obtain ⟨C,cb,cp,wp,left,right⟩ := split ne blocked
  let W := B \ C
  have all : Set.MapsTo (fun X => X \ C) ↑T.shatterer ↑W.powerset := by
    intro X hx
    obtain ⟨Y,hy,xy⟩ := (mem_shatterer.mp hx).exists_superset
    exact mem_powerset.mpr (sdiff_subset_sdiff (xy.trans (mem_powerset.mp (sub hy))) (Subset.refl _))
  have mass : #T.shatterer = ∑ Z ∈ W.powerset, #(atOutside T.shatterer C Z) :=
    card_eq_sum_card_fiberwise all
  have sum := sum_le_sum (s := W.powerset) (fun Z hz =>
    single_fibre cp wp left right (mem_powerset.mp hz))
  have em : ∅ ∈ W.powerset := mem_powerset.mpr (empty_subset _)
  have un : W ∈ W.powerset := mem_powerset.mpr (Subset.refl _)
  simp only [sum_add_distrib,← mass,sum_ite_eq',show B \ C = W from rfl,em,un,
    ite_true,sum_const,smul_eq_mul,card_powerset] at sum
  have num : #W + (#C-1) = #B-1 := by
    have e : #W + #C = #B := card_sdiff_add_card_eq_card cb
    have := card_pos.mpr cp
    omega
  rw [← pow_add,num] at sum
  have := card_le_card_shatterer T
  omega

def good (T : Finset (Finset α)) (V : Finset α) :=
  V.filter (fun x => ∀ y ∈ V, y ≠ x → T.Shatters {x,y})

lemma good_mem : x ∈ good T V ↔ x ∈ V ∧ ∀ y ∈ V, y ≠ x → T.Shatters {x,y} := mem_filter

lemma project_shatters (ht : (traces T B).Shatters X) (sub : X ⊆ B) : T.Shatters X := by
  intro Z hz
  obtain ⟨Y,hy,e⟩ := ht hz
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hy
  exact ⟨U,hu,by rwa [inter_comm U B,← inter_assoc,inter_eq_left.mpr sub] at e⟩

lemma remaining (T : Finset (Finset α)) (V : Finset α) :
    Blocked (traces T (V \ good T V)) (V \ good T V) := by
  intro x hx
  obtain ⟨xv,n⟩ := mem_sdiff.mp hx
  have no : ¬ (∀ y ∈ V, y ≠ x → T.Shatters {x,y}) := fun a => n (good_mem.mpr ⟨xv,a⟩)
  push Not at no
  obtain ⟨y,yv,yx,fail⟩ := no
  have ny : y ∈ V \ good T V := mem_sdiff.mpr ⟨yv,
    fun h => fail (swap ((good_mem.mp h).2 x xv yx.symm))⟩
  exact ⟨y,ny,yx,fun p => fail (project_shatters p
    (insert_subset (mem_sdiff.mpr ⟨xv,n⟩) (singleton_subset_iff.mpr ny)))⟩

theorem exterior_cap (T : Finset (Finset α)) (V : Finset α) :
    2*#(traces T (V \ good T V)) ≤ 2^#(V \ good T V)+2 := by
  let B := V \ good T V
  have sp := FiveBottom.trace_space T B
  change 2*#(traces T B) ≤ 2^#B+2
  by_cases ne : B.Nonempty
  · have b := blocked_bound sp ne (remaining T V)
    have pos := card_pos.mpr ne
    have q : (2:ℕ)^#B = 2^(#B-1)*2 := by
      simpa only [Nat.sub_add_cancel pos] using pow_succ (2:ℕ) (#B-1)
    omega
  have g := card_le_card sp
  have z := not_nonempty_iff_eq_empty.mp ne
  rw [card_powerset,z,card_empty,pow_zero] at g
  rw [z,card_empty,pow_zero]
  omega

lemma exterior_ne_one (T : Finset (Finset α)) (V : Finset α) :
    #(V \ good T V) ≠ 1 := by
  intro one
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have b := remaining T V
  rw [eq] at b
  obtain ⟨y,hy,n,_⟩ := b z (mem_singleton_self _)
  exact n (mem_singleton.mp hy)

lemma recover (sub : T ⊆ V.powerset) (hx : X ∈ T) (hy : Y ∈ T)
    (m : K \ X = K \ Y) (e : X ∩ (V \ K) = Y ∩ (V \ K)) : X = Y := by
  ext a
  have u : a ∈ X → a ∈ V := fun h => mem_powerset.mp (sub hx) h
  have v : a ∈ Y → a ∈ V := fun h => mem_powerset.mp (sub hy) h
  have p : a ∈ K \ X ↔ a ∈ K \ Y := m ▸ Iff.rfl
  have q : a ∈ X ∩ (V \ K) ↔ a ∈ Y ∩ (V \ K) := e ▸ Iff.rfl
  simp only [mem_sdiff,mem_inter] at p q
  tauto

theorem product_bound (sub : T ⊆ V.powerset) (K : Finset α) :
    #T ≤ 2^#K * #(traces T (V \ K)) := by
  rw [← card_powerset,← card_product]
  apply card_le_card_of_injOn (fun X => (K \ X,X ∩ (V \ K)))
  · exact fun _ hx => mem_product.mpr ⟨mem_powerset.mpr sdiff_subset,
      mem_image_of_mem _ hx⟩
  intro X hx Y hy pair
  obtain ⟨m,e⟩ := Prod.mk.inj pair
  exact recover sub hx hy m e

lemma fixed (sub : T ⊆ V.powerset) (K W : Finset α) :
    #{X ∈ T | K \ X = W} ≤ #(traces T (V \ K)) := by
  apply card_le_card_of_injOn (fun X => X ∩ (V \ K))
  · exact fun _ t => mem_image_of_mem _ (mem_filter.mp t).1
  intro X hx Y hy e
  obtain ⟨tx,mx⟩ := mem_filter.mp hx
  obtain ⟨ty,my⟩ := mem_filter.mp hy
  exact recover sub tx ty (mx.trans my.symm) e

theorem omissions (sub : T ⊆ V.powerset) (K : Finset α) :
    2 * #T ≤ (∑ x ∈ K, #{X ∈ T | x ∉ X}) + (#K+2) * #(traces T (V \ K)) := by
  let P := #(traces T (V \ K))
  have one (X : Finset α) :
      2 ≤ #(K \ X) + 2*(if K \ X = ∅ then 1 else 0) +
        ∑ x ∈ K, (if K \ X = {x} then 1 else 0) := by
    by_cases e : K \ X = ∅
    · rw [ite_eq_left e]
      omega
    by_cases n : #(K \ X) = 1
    · obtain ⟨y,hy⟩ := card_eq_one.mp n
      have yk : y ∈ K := (mem_sdiff.mp (hy.symm ▸ mem_singleton_self y : y ∈ K \ X)).1
      simp only [hy,card_singleton,(singleton_nonempty y).ne_empty,ite_false,singleton_inj,sum_ite_eq,yk,
        ite_true]
      omega
    have b := card_pos.mpr (ne_empty_iff_nonempty.mp e)
    omega
  have tot := sum_le_sum (s := T) (fun X _ => one X)
  have m : ∑ X ∈ T, #(K \ X) = ∑ x ∈ K, #{X ∈ T | x ∉ X} := by
    have eq (X : Finset α) : K \ X = {x ∈ K | x ∉ X} := by ext; simp
    simp only [eq,card_filter]
    rw [sum_comm]
  have c : (∑ x ∈ K, #{X ∈ T | K \ X = {x}}) ≤ #K * P := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := K) (fun x _ => fixed sub K {x}))
  have d : #{X ∈ T | K \ X = ∅} ≤ P := fixed sub K ∅
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_add_distrib,m,
    ← mul_sum,← card_filter,sum_comm (s := T) (t := K)] at tot
  simp only [← card_filter] at tot
  change _ ≤ _ + (#K+2) * P
  rw [add_mul]
  omega

lemma pow_linear (g : ℕ) (big : 2 ≤ g) : 3*g ≤ 2^g + 2 ∧ 2*g ≤ 2^g := by
  induction g, big using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

theorem numerical {g m p s : ℕ} (two : 2 ≤ g) (ne : m ≠ 1)
    (space : p ≤ 2^m) (cap : 2*p ≤ 2^m+2) (half : 2^(m+g) < 2*s) :
    (g+2)*p ≤ s + m + 1 := by
  rw [pow_add] at half
  obtain ⟨a,b⟩ := pow_linear g two
  by_cases em : m = 0
  · rw [em,pow_zero,one_mul] at half
    rw [em,pow_zero] at space
    have := Nat.mul_le_mul_left (g+2) space
    omega
  have f : 1 ≤ 2^m := Nat.one_le_two_pow
  have x := Nat.mul_le_mul_left (g+2) cap
  have u := Nat.mul_le_mul_left (2^m) a
  have v := Nat.mul_le_mul_left (2*g-4) f
  have w : 2*g-4+4=2*g := by omega
  have hm : 2 ≤ m := by omega
  nlinarith [congrArg (fun t => 2^m*t) w]

lemma enough (sub : T ⊆ V.powerset) (half : 2^#V < 2*#T)
    (two : 2 ≤ #(good T V)) :
    #T ≤ #V + 1 + ∑ x ∈ good T V, (#{X ∈ T | x ∉ X} - 1) := by
  let K := good T V
  let B := V \ K
  have cnt : #B + #K = #V := card_sdiff_add_card_eq_card (show K ⊆ V from filter_subset _ _)
  have sp := card_le_card (FiveBottom.trace_space T B)
  rw [card_powerset] at sp
  have n := numerical two (exterior_ne_one T V) sp (exterior_cap T V)
    (show 2^(#B+#K) < 2*#T by rw [cnt]; exact half)
  have cost : (#K+2)*#(traces T B) ≤ #T + #B + 1 := n
  have o := omissions sub K
  change 2*#T ≤ _ + (#K+2)*#(traces T B) at o
  have trim := sum_le_sum (s := K) (fun x _ => show #{X ∈ T | x ∉ X} ≤
    (#{X ∈ T | x ∉ X} - 1) + 1 by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at trim
  change #T ≤ #V + 1 + ∑ x ∈ K, (#{X ∈ T | x ∉ X} - 1)
  omega

theorem many_good (sub : T ⊆ V.powerset) (heavy : 2^#V + 4 < 2*#T) :
    2 ≤ #(good T V) := by
  let K := good T V
  let B := V \ K
  have cnt : #B + #K = #V := card_sdiff_add_card_eq_card (show K ⊆ V from filter_subset _ _)
  have cap : 2*#(traces T B) ≤ 2^#B+2 := exterior_cap T V
  have prod : #T ≤ 2^#K * #(traces T B) := product_bound sub K
  rw [← cnt,pow_add] at heavy
  change 2 ≤ #K
  by_contra! low
  have t : 2^#K ≤ 2 := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show #K ≤ 1 by omega)).trans (by decide)
  nlinarith [Nat.mul_le_mul_left (2^#K) cap]

theorem reserve (sub : T ⊆ V.powerset) (heavy : 2^#V + 4 < 2*#T) :
    #T ≤ #V + 1 + ∑ x ∈ good T V, (#{X ∈ T | x ∉ X} - 1) :=
  enough sub (by omega) (many_good sub heavy)

end Frankl.ShatteredPairs
