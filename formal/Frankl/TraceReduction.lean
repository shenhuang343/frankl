module

public import Frankl.MinimumProjection

/-!
# Degree gaps and the removal of one or two half-frequency marks
-/
@[expose] public section
namespace Frankl.TraceReduction
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}


def gap (F : Finset (Finset α)) (x : α) : ℤ := (#F : ℤ) - 2 * degree F x

def Result (F : Finset (Finset α)) (r : ℕ) : Prop :=
  ∃ H : Finset (Finset α), Failure H ∧ #H ≤ #F + r

lemma back {p q : ℕ} (h : Result H p) (bound : #H + p ≤ #G + q) :
    Result G q := by
  obtain ⟨K,s,t⟩ := h
  exact ⟨K,s,by omega⟩

lemma strict (hc : Joined G) (size : 2 ≤ #G) (h : ∀ x, 1 ≤ gap G x) :
    Result G 0 := by
  refine ⟨G,⟨hc,size,fun x => ?_⟩,le_rfl⟩
  have := h x
  unfold gap at this
  omega

lemma basic (G : Finset (Finset α)) (x : α) (h : 0 ≤ gap G x) :
    2 * degree G x ≤ #G := by unfold gap at h; omega

lemma parity (zero : gap G a = 0) (x : α) (pos : 0 < gap G x) :
    2 ≤ gap G x := by unfold gap at *; omega

lemma lower (hc : Joined G) (ep : ∅ ∈ G) (i : α) :
    Joined (without G i) ∧ ∅ ∈ without G i := by
  refine ⟨?_,missing.mpr ⟨ep,notMem_empty _⟩⟩
  intro A ha B hb
  obtain ⟨u,v⟩ := missing.mp ha
  obtain ⟨w,z⟩ := missing.mp hb
  exact missing.mpr ⟨hc _ u _ w,by simp [v,z]⟩

/-- The lower slice has half the size and at most half each other degree. -/
theorem strip (hc : Joined G) (single : {i} ∈ G) (h : gap G i = 0) :
    #G = 2 * #(without G i) ∧
      ∀ x, gap G x ≤ 2 * gap (without G i) x := by
  let Q := without G i
  have e : degree G i + #Q = #G := card_filter_add_card_filter_not (s := G) (fun A => i ∈ A)
  unfold gap at h
  have size : #G = 2 * #Q := by omega
  refine ⟨size,fun x => ?_⟩
  let A := {X ∈ Q | x ∈ X}
  have sub : A ⊆ Q := filter_subset _ _
  have bound : A ∪ A.image (insert i) ⊆ {X ∈ G | x ∈ X} := by
    intro R hr
    rcases mem_union.mp hr with l|l
    · exact mem_filter.mpr ⟨(missing.mp (sub l)).1,(mem_filter.mp l).2⟩
    obtain ⟨W,hw,rfl⟩ := mem_image.mp l
    have t := hc _ single _ (missing.mp (sub hw)).1
    rw [singleton_union] at t
    exact mem_filter.mpr ⟨t,mem_insert_of_mem (mem_filter.mp hw).2⟩
  have dis : Disjoint A (A.image (insert i)) := by
    refine disjoint_left.mpr (fun X hx hy => ?_)
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
    exact (missing.mp (sub hx)).2 (mem_insert_self ..)
  have ct := card_le_card bound
  rw [card_union_of_disjoint dis,MinimumProjection.insert_count sub] at ct
  change degree Q x + degree Q x ≤ degree G x at ct
  change gap G x ≤ 2 * gap Q x
  unfold gap
  omega

lemma zero_absent (G : Finset (Finset α)) (i : α) :
    gap (without G i) i = #(without G i) := by
  have e : degree (without G i) i = 0 := by
    unfold degree
    rw [card_eq_zero]
    ext X
    simp [without]
  simp only [gap,e,Nat.cast_zero,mul_zero,sub_zero]

theorem one_free (hc : Joined G) (ep : ∅ ∈ G) (size : 3 ≤ #G)
    (cap : 0 ≤ gap G a) (out : ∀ x, x ≠ a → 2 ≤ gap G x) :
    Result G 1 := by
  by_cases h : gap G a = 0
  · by_cases s : {a} ∈ G
    · obtain ⟨n,g⟩ := strip hc s h
      have t := strict (lower hc ep a).1 (by omega) (fun x => by
        by_cases e : x = a
        · subst x
          rw [zero_absent]
          omega
        have := g x
        have := out _ e
        omega)
      exact back t (by omega)
    refine TwoMarks.one hc ep (by omega) s (basic _ _ cap) (fun x hx => ?_)
    have := out x hx
    unfold gap at this
    omega
  apply back (strict hc (by omega) ?_) (by omega : #G + 0 ≤ #G + 1)
  intro x
  by_cases n : x = a
  · subst x
    omega
  have := out x n
  omega


lemma strip_two (hc : Joined G) (ep : ∅ ∈ G) (size : 5 ≤ #G)
    (ha : gap G a = 0) (hb : gap G b = 0)
    (out : ∀ x, x ≠ a → x ≠ b → 4 ≤ gap G x) (s : {a} ∈ G) :
    Result G 3 := by
  obtain ⟨n,g⟩ := strip hc s ha
  obtain ⟨u,v⟩ := lower hc ep a
  have t := one_free u v (by omega)
    (show 0 ≤ gap (without G a) b by have := g b; omega) (fun x hx => by
      by_cases e : x = a
      · subst x
        rw [zero_absent]
        omega
      have := g x
      have := out _ e hx
      omega)
  exact back t (by omega)

theorem two_free (hc : Joined G) (ep : ∅ ∈ G) (size : 5 ≤ #G)
    (ha : 0 ≤ gap G a) (hb : 0 ≤ gap G b)
    (out : ∀ x, x ≠ a → x ≠ b → 4 ≤ gap G x) :
    Result G 3 := by
  by_cases za : gap G a = 0
  · by_cases zb : gap G b = 0
    · by_cases s : {a} ∈ G
      · exact strip_two hc ep size za zb out s
      by_cases t : {b} ∈ G
      · exact strip_two hc ep size zb za (fun x h k => out x k h) t
      unfold gap at za zb
      refine TwoMarks.two hc ep (by omega) s t (by omega) (by omega) (fun x xa xb => ?_)
      have := out x xa xb
      unfold gap at this
      omega
    have t := one_free hc ep (by omega) ha (fun x hx => by
      by_cases e : x = b
      · subst x
        exact parity za b (by omega)
      have := out _ hx e
      omega)
    exact back t (by omega)
  by_cases zb : gap G b = 0
  · have t := one_free hc ep (by omega) hb (fun x hx => by
      by_cases e : x = a
      · subst x
        exact parity zb a (by omega)
      have := out _ e hx
      omega)
    exact back t (by omega)
  have t := strict hc (by omega) (fun x => by
    by_cases r : x = a
    · subst x; omega
    by_cases s : x = b
    · subst x; omega
    have := out _ r s
    omega)
  exact back t (by omega)

/-- Amounts sufficient to finish by invoking the zero-, one- or two-mark case.
    The argument r is the remaining number of permitted additions. -/
def Ready (u v w r : ℤ) : Prop :=
  (0 ≤ r ∧ 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w) ∨
  (1 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    ((2 ≤ v ∧ 2 ≤ w) ∨ (2 ≤ u ∧ 2 ≤ w) ∨ (2 ≤ u ∧ 2 ≤ v))) ∨
  (3 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ (4 ≤ u ∨ 4 ≤ v ∨ 4 ≤ w))

theorem finish {u v w r : ℤ} {n : ℕ} (hc : Joined G) (ep : ∅ ∈ G)
    (size : 5 ≤ #G)
    (x : u ≤ gap G a) (y : v ≤ gap G b) (z : w ≤ gap G c)
    (out : ∀ t, t ≠ a → t ≠ b → t ≠ c → r + 1 ≤ gap G t)
    (fits : (#G : ℤ) + r ≤ n)
    (ok : Ready u v w r) :
    ∃ H : Finset (Finset α), Failure H ∧ #H ≤ n := by
  have useResult {p : ℕ} (q : (p : ℤ) ≤ r) (h : Result G p) :
      ∃ H : Finset (Finset α), Failure H ∧ #H ≤ n := by
    obtain ⟨K,l,m⟩ := h
    exact ⟨K,l,by omega⟩
  rcases ok with ⟨p,s,t,f⟩|⟨p,s,t,f,d⟩|⟨p,s,t,f,d⟩
  · apply useResult (p := 0) (by omega) (strict hc (by omega) ?_)
    intro i
    by_cases l : i = a
    · subst i; omega
    by_cases m : i = b
    · subst i; omega
    by_cases o : i = c
    · subst i; omega
    have := out _ l m o
    omega
  · apply useResult (p := 1) (by omega)
    rcases d with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩
    · apply one_free hc ep (by omega) (le_trans s x)
      intro i l
      by_cases m : i = b
      · subst i; omega
      by_cases o : i = c
      · subst i; omega
      have := out _ l m o
      omega
    · apply one_free hc ep (by omega) (le_trans t y)
      intro i m
      by_cases l : i = a
      · subst i; omega
      by_cases o : i = c
      · subst i; omega
      have := out _ l m o
      omega
    apply one_free hc ep (by omega) (le_trans f z)
    intro i o
    by_cases l : i = a
    · subst i; omega
    by_cases m : i = b
    · subst i; omega
    have := out _ l m o
    omega
  apply useResult (p := 3) (by omega)
  rcases d with d|d|d
  · apply two_free hc ep size (le_trans t y) (le_trans f z)
    intro i m o
    by_cases l : i = a
    · subst i; omega
    have := out _ l m o
    omega
  · apply two_free hc ep size (le_trans s x) (le_trans f z)
    intro i l o
    by_cases m : i = b
    · subst i; omega
    have := out _ l m o
    omega
  apply two_free hc ep size (le_trans s x) (le_trans t y)
  intro i l m
  by_cases o : i = c
  · subst i; omega
  have := out _ l m o
  omega


lemma strip_three (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G)
    (ha : gap G a = 0) (hb : 0 ≤ gap G b) (hz : 0 ≤ gap G c)
    (out : ∀ x, x ≠ a → x ≠ b → x ≠ c → 8 ≤ gap G x) (s : {a} ∈ G) :
    Result G 7 := by
  obtain ⟨n,g⟩ := strip hc s ha
  obtain ⟨u,v⟩ := lower hc ep a
  have t := two_free u v (by omega)
    (show 0 ≤ gap (without G a) b by have := g b; omega)
    (show 0 ≤ gap (without G a) c by have := g c; omega) (fun x h k => by
      by_cases e : x = a
      · subst x
        rw [zero_absent]
        omega
      have := g x
      have := out _ e h k
      omega)
  exact back t (by omega)

lemma erased (h : X ∈ G) (x : α) :
    gap (G.erase X) x = gap G x + if x ∈ X then 1 else -1 := by
  have n := card_erase_of_mem h
  have := card_pos.mpr ⟨_,h⟩
  unfold gap
  split
  next t => have := drop_one h t; omega
  next t =>
    have e : degree (G.erase X) x = degree G x := by
      unfold degree
      rw [filter_erase,erase_eq_of_notMem (by simp [t])]
    omega

lemma filled (G : Finset (Finset α)) (U : Finset α) (x : α) :
    gap (fill G U) x = gap G x + gap (TwoMarks.extra G U) x := by
  obtain ⟨n,h⟩ := gain G U
  have := h x
  unfold gap
  omega

lemma loss (G : Finset (Finset α)) (U : Finset α) (x : α) :
    gap G x - #(TwoMarks.extra G U) ≤ gap (fill G U) x := by
  rw [filled]
  have := deg_bound (TwoMarks.extra G U) x
  unfold gap
  omega

lemma survives (X : Finset α) (g : Generator G Y) (ne : Y ≠ X) :
    Generator (G.erase X) Y :=
  ⟨mem_erase.mpr ⟨ne,g.1⟩,g.2.1,fun _ ha _ hb =>
    g.2.2 _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2⟩

lemma ep_erase (e : ∅ ∈ G) (g : Generator G X) : ∅ ∈ G.erase X :=
  mem_erase.mpr ⟨g.2.1.ne_empty.symm,e⟩

end Frankl.TraceReduction
