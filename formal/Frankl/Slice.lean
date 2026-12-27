module

public import Frankl.Cut
public import Frankl.Grouping

/-!
# Finite level sets for real weights

A finite family of real levels suffices, including for positive parts of
edge differences. The second application upgrades the combinatorial cut
bound to the real-weight inequality on the whole cube.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

/-- Widths of the steps between consecutive values. The zero level,
if listed, has width zero. -/
theorem step_widths (B : Finset ℝ) (h : ∀ z ∈ B, 0 ≤ z) :
    ∃ u : ℝ → ℝ, (∀ r ∈ B, 0 ≤ u r) ∧
      (∀ z ∈ B, (∑ r ∈ B, if r ≤ z then u r else 0) = z) ∧
      (∑ r ∈ B, u r) ∈ insert 0 B := by
  induction B using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a B ha ih =>
    have small : ∀ z ∈ B, 0 ≤ z := fun z hz => h z (mem_insert_of_mem hz)
    obtain ⟨u,hu,step,last⟩ := ih small
    let s := ∑ r ∈ B, u r
    have le : s ≤ a := by
      rcases mem_insert.mp last with h0|hb
      · exact h0.le.trans (h a (mem_insert_self a B))
      · exact (ha s hb).le
    have no : a ∉ B := fun he => lt_irrefl a (ha a he)
    let v := fun r : ℝ => if r = a then a-s else u r
    have old : ∀ r ∈ B, v r = u r := fun r hr => ite_eq_right (ha r hr).ne
    have total : (∑ r ∈ insert a B, v r) = a := by
      rw [sum_insert no, sum_congr rfl old]
      change v a + s = a
      simp [v]
    refine ⟨v,?_,?_,total.symm ▸ mem_insert_of_mem (mem_insert_self a B)⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hb
      · simp [v,sub_nonneg.mpr le]
      · rw [old z hb]
        exact hu z hb
    intro z hz
    rcases mem_insert.mp hz with rfl|hb
    · refine Eq.trans (sum_congr rfl ?_) total
      intro r hr
      apply ite_eq_left
      rcases mem_insert.mp hr with rfl|hr
      · exact le_rfl
      · exact (ha _ hr).le
    rw [sum_insert no,ite_eq_right (ha _ hb).not_ge,zero_add]
    refine Eq.trans (sum_congr rfl ?_) (step z hb)
    intro r hr
    rw [old r hr]

/-- Integrate every nonempty upper level of a finite weighted family.
The score may have arbitrary signs. -/
theorem integrate_levels {β : Type*} (A : Finset β) (w f : β → ℝ) {b M : ℝ}
    (lo : ∀ x ∈ A, 0 ≤ w x) (hi : ∀ x ∈ A, w x ≤ M)
    (hm : 0 ≤ M) (hb : 0 ≤ b)
    (level : ∀ t : ℝ, 0 < t → t ≤ M →
      ∑ x ∈ A with t ≤ w x, f x ≤ b) :
    ∑ x ∈ A, w x * f x ≤ M*b := by
  let B := A.image w
  have nonneg : ∀ t ∈ B, 0 ≤ t := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact lo _ hx
  have small : ∀ t ∈ B, t ≤ M := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hi _ hx
  obtain ⟨u,hu,step,last⟩ := step_widths B nonneg
  have sumle : (∑ r ∈ B, u r) ≤ M := by
    rcases mem_insert.mp last with h0|h1
    · rwa [h0]
    · exact small _ h1
  calc
    _ = ∑ r ∈ B, u r * ∑ x ∈ A with r ≤ w x, f x := by
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      conv_lhs => lhs; rw [← step (w x) (mem_image_of_mem w hx)]
      simp only [sum_mul,ite_mul,zero_mul]
    _ ≤ ∑ r ∈ B, u r * b := by
      refine sum_le_sum fun r hr => ?_
      rcases (nonneg r hr).eq_or_lt with rfl|pos
      · have van : u 0 = 0 := by
          refine le_antisymm ?_ (hu _ hr)
          have hz := step 0 hr
          have hn : ∀ t ∈ B, 0 ≤ if t ≤ 0 then u t else 0 := by
            intro t ht
            split
            · exact hu t ht
            · exact le_rfl
          have z := single_le_sum hn hr
          simpa only [hz,ite_eq_left (le_refl _)] using z
        simp [van]
      · exact mul_le_mul_of_nonneg_left (level r pos (small _ hr)) (hu _ hr)
    _ = (∑ r ∈ B, u r)*b := (sum_mul B u b).symm
    _ ≤ M*b := mul_le_mul_of_nonneg_right sumle hb

/-- One family of nonnegative widths works for every vertex and every
edge, including those with a zero endpoint. -/
theorem positive_steps {β : Type*} (A : Finset β) (w : β → ℝ)
    (lo : ∀ x ∈ A, 0 ≤ w x) :
    ∃ (B : Finset ℝ) (u : ℝ → ℝ),
      (∀ r ∈ B, 0 < r ∧ 0 ≤ u r) ∧
      (∀ x ∈ A, (∑ r ∈ B, if r ≤ w x then u r else 0) = w x) ∧
      (∀ x ∈ A, ∀ y ∈ A,
        (∑ r ∈ B, if ¬r ≤ w x ∧ r ≤ w y then u r else 0) = max (w y-w x) 0) := by
  let B := (A.image w).filter (0 < ·)
  have pos : ∀ r ∈ B, 0 < r := fun _ hr => (mem_filter.mp hr).2
  obtain ⟨u,hu,step,_⟩ := step_widths B (fun r hr => (pos r hr).le)
  have sing : ∀ x ∈ A, (∑ r ∈ B, if r ≤ w x then u r else 0) = w x := by
    intro x hx
    rcases (lo x hx).eq_or_lt with h0|hp
    · rw [← h0]
      exact sum_eq_zero fun r hr => ite_eq_right (pos r hr).not_ge
    exact step _ (mem_filter.mpr ⟨mem_image_of_mem w hx,hp⟩)
  refine ⟨B,u,fun r hr => ⟨pos r hr,hu r hr⟩,sing,?_⟩
  intro x hx y hy
  rcases le_total (w x) (w y) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (sing y hy) (sing x hx))
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ≤ w x
    · simp [hr,hr.trans h]
    · simp [hr]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    refine sum_eq_zero fun r _ => ite_eq_right ?_
    exact fun z => z.1 (z.2.trans h)

variable {α : Type*} [DecidableEq α] {s : Finset α} {B : CubeFamily α}

/-- Incoming variation for a nonnegative real function supported by a
rising event. No monotonicity of the function is assumed. -/
theorem weighted_cut {a b : ℕ} (hs : B ⊆ s.powerset) (hr : Rising s B)
    (test : ∀ k ≤ #B, a*k + b*(2*F (2^#s-k)) ≤ b*(#s*(2^#s-k)))
    (w : Finset α → ℝ) (lo : ∀ x ∈ s.powerset, 0 ≤ w x)
    (supp : ∀ x ∈ s.powerset, 0 < w x → x ∈ B) :
    (a:ℝ)*(∑ x ∈ s.powerset, w x) ≤
    (b:ℝ)*∑ x ∈ s.powerset, ∑ i ∈ s, max (w (insert i x) - w x) 0 := by
  obtain ⟨C,u,hu,one,two⟩ := positive_steps s.powerset w lo
  let A := fun t : ℝ => s.powerset.filter fun x => t ≤ w x
  have sub : ∀ t ∈ C, A t ⊆ B := by
    intro t ht x hx
    have m := mem_filter.mp hx
    exact supp x m.1 ((hu t ht).1.trans_le m.2)
  have cost : (∑ t ∈ C, u t * (#(A t):ℝ)) = ∑ x ∈ s.powerset, w x := by
    calc
      _ = ∑ t ∈ C, ∑ x ∈ s.powerset, if t ≤ w x then u t else 0 := by
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl one
  have bound : (∑ t ∈ C, u t * (incoming s (A t):ℝ)) =
      ∑ x ∈ s.powerset, ∑ i ∈ s, max (w (insert i x) - w x) 0 := by
    simp only [incoming,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have m : insert i x ∈ s.powerset := mem_powerset.mpr
      (insert_subset_iff.mpr ⟨hi,mem_powerset.mp hx⟩)
    rw [← two _ hx _ m]
    refine sum_congr rfl fun t _ => ?_
    simp [enter,A,hx,m]
  rw [← cost,← bound,mul_sum,mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_left_comm (a:ℝ),mul_left_comm (b:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hu t ht).2
  exact_mod_cast cut_bound hs hr test (sub t ht)

/-- When support is full and nonempty, equality forces the whole
support to attain equality already for its unweighted cut. -/
theorem weighted_cut_eq {a b : ℕ} (hs : B ⊆ s.powerset) (hr : Rising s B)
    (test : ∀ k ≤ #B, a*k + b*(2*F (2^#s-k)) ≤ b*(#s*(2^#s-k)))
    (w : Finset α → ℝ) (lo : ∀ x ∈ s.powerset, 0 ≤ w x)
    (supp : ∀ x ∈ s.powerset, 0 < w x ↔ x ∈ B)
    (ne : B.Nonempty)
    (eq : (a:ℝ)*(∑ x ∈ s.powerset, w x) =
      (b:ℝ)*∑ x ∈ s.powerset, ∑ i ∈ s, max (w (insert i x) - w x) 0) :
    a * #B = b * incoming s B := by
  obtain ⟨z,hz,least⟩ := exists_min_image B w ne
  let r := w z
  have pos : 0 < r := (supp z (hs hz)).mpr hz
  let f := fun x => w x - if x ∈ B then r else 0
  have nonneg : ∀ x ∈ s.powerset, 0 ≤ f x := by
    intro x hx
    by_cases mem : x ∈ B
    · simpa only [f,ite_eq_left mem,sub_nonneg] using least x mem
    · simpa only [f,ite_eq_right mem,sub_zero] using lo x hx
  have sub : ∀ x ∈ s.powerset, 0 < f x → x ∈ B := by
    intro x hx hp
    apply (supp _ hx).mp
    exact hp.trans_le (sub_le_self _ (by split <;> first | exact pos.le | exact le_rfl))
  have total : (∑ x ∈ s.powerset, f x) = (∑ x ∈ s.powerset, w x) - r*(#B:ℝ) := by
    have good : s.powerset.filter (· ∈ B) = B := by
      ext x
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun h => hs h
    dsimp only [f]
    rw [sum_sub_distrib,← sum_filter,good,sum_const,nsmul_eq_mul,mul_comm]
  have edges : (∑ x ∈ s.powerset, ∑ i ∈ s, max (f (insert i x) - f x) 0) =
      (∑ x ∈ s.powerset, ∑ i ∈ s, max (w (insert i x) - w x) 0) -
      r*(incoming s B:ℝ) := by
    simp only [incoming,Nat.cast_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
    by_cases h : x ∈ B
    · simp [f,enter,h,hr x h i hi]
    · by_cases t : insert i x ∈ B
      · have zero := le_antisymm (not_lt.mp (mt (supp _ hx).mp h)) (lo _ hx)
        have l : r ≤ w (insert i x) := least _ t
        simp [f,enter,h,t,zero,max_eq_left (sub_nonneg.mpr l),
          max_eq_left (pos.le.trans l)]
      · simp [f,enter,h,t]
  have p := weighted_cut hs hr test f nonneg sub
  rw [total,edges] at p
  apply le_antisymm (cut_bound hs hr test Subset.rfl)
  have t : (b:ℝ)*(incoming s B:ℝ) ≤ (a:ℝ)*(#B:ℝ) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [eq,p]
  exact_mod_cast t

/-- For a decreasing base function, the positive variation of its
restriction to an event counts exactly the edges entering the event. -/
theorem incoming_weight (w : Finset α → ℝ) (lo : ∀ x ∈ s.powerset, 0 ≤ w x)
    (dec : ∀ x ∈ s.powerset, ∀ i ∈ s, w (insert i x) ≤ w x) (B : CubeFamily α) :
    (∑ x ∈ s.powerset, ∑ i ∈ s, max ((if insert i x ∈ B then w (insert i x) else 0) -
      (if x ∈ B then w x else 0)) 0) =
    ∑ x ∈ s.powerset, ∑ i ∈ s, (enter B x i:ℝ)*w (insert i x) := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
  have t := lo (insert i x) (mem_powerset.mpr
    (insert_subset_iff.mpr ⟨hi,mem_powerset.mp hx⟩))
  have p := lo x hx
  have diff := sub_nonpos.mpr (dec x hx i hi)
  by_cases a : x ∈ B <;> by_cases b : insert i x ∈ B <;>
    simp [enter,a,b,max_eq_right diff,max_eq_left t,max_eq_right (neg_nonpos.mpr p)]

end Frankl
