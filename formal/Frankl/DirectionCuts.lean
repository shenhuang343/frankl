module

public import Frankl.StopRanks

/-!
# Extending directional edge inequalities from increasing sets
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {t : ℝ}

noncomputable def cost (S : Finset α) (q : α → ℝ) (A : CubeFamily α) : ℝ :=
  ∑ j ∈ S, q j * (∑ X ∈ S.powerset, (enter A X j:ℝ))

def Pays (S : Finset α) (q : α → ℝ) (t : ℝ) (B : CubeFamily α) : Prop :=
  ∀ A ⊆ B, Rising S A → t*#A ≤ cost S q A

lemma compression (A : CubeFamily α) (hi : i ∈ S) (p : ∀ j ∈ S, 0 ≤ q j) :
    cost S q (raiseFace i A) + cost S q (trimFace i A) ≤ 2*cost S q A := by
  unfold cost
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (p _ hj)
  norm_cast
  rw [paired_sum hi,paired_sum (g:=fun x => enter (trimFace i A) x j) hi,
    paired_sum (g:=fun x => enter A x j) hi,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun x hx => vertical_and_horizontal _
    (fun h => notMem_erase i S (mem_powerset.mp hx h)) _

theorem extend (p : ∀ j ∈ S, 0 ≤ q j) (hs : B ⊆ S.powerset) (hb : Rising S B)
    (test : Pays S q t B) : ∀ A ⊆ B, t*#A ≤ cost S q A := by
  have step (U : Finset α) (ht : U ⊆ S) :
      ∀ A ⊆ B, Rising (S \ U) A → t*#A ≤ cost S q A := by
    induction U using Finset.induction_on with
    | empty => simpa [Pays] using test
    | @insert i U hit ih =>
      intro A ha rise
      have hi := ht (mem_insert_self i U)
      specialize ih ((subset_insert _ _).trans ht)
      obtain ⟨hl,hr⟩ := both_subset ha hb hi
      obtain ⟨left,right⟩ := rise.both i
      have e : insert i (S \ insert i U) = S \ U := by
        ext j
        by_cases eq : j = i <;> simp [eq,hi,hit]
      rw [e] at left right
      have f := (add_le_add (ih _ hl left) (ih _ hr right)).trans (compression A hi p)
      have d : (#(raiseFace i A):ℝ)+#(trimFace i A) = 2*#A := by
        exact_mod_cast mass_compression (ha.trans hs) hi
      rw [← mul_add,d] at f
      linarith only [f]
  intro A h
  exact step S Subset.rfl A h (by simp [Rising])

theorem integrate (p : ∀ j ∈ S, 0 ≤ q j) (hs : B ⊆ S.powerset)
    (hb : Rising S B) (test : Pays S q t B)
    (f : Finset α → ℝ) (lo : ∀ x ∈ S.powerset, 0 ≤ f x)
    (supp : ∀ x ∈ S.powerset, 0 < f x → x ∈ B) :
    t*(∑ x ∈ S.powerset, f x) ≤
    ∑ i ∈ S, q i * ∑ x ∈ S.powerset, max (f (insert i x) - f x) 0 := by
  obtain ⟨C,u,hu,one,two⟩ := positive_steps S.powerset f lo
  let D := fun r : ℝ => S.powerset.filter fun x => r ≤ f x
  have sub : ∀ r ∈ C, D r ⊆ B := by
    intro r hr x hx
    have m := mem_filter.mp hx
    exact supp x m.1 ((hu r hr).1.trans_le m.2)
  have size : (∑ r ∈ C, u r * (#(D r):ℝ)) = ∑ x ∈ S.powerset, f x := by
    calc
      _ = ∑ r ∈ C, ∑ x ∈ S.powerset, if r ≤ f x then u r else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl one
  have bound : (∑ r ∈ C, u r * cost S q (D r)) =
      ∑ i ∈ S, q i * ∑ x ∈ S.powerset, max (f (insert i x) - f x) 0 := by
    simp only [cost,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    have m : insert i x ∈ S.powerset := mem_powerset.mpr
      (insert_subset_iff.mpr ⟨hi,mem_powerset.mp hx⟩)
    rw [← two _ hx _ m,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_left_comm]
    simp [enter,D,hx,m]
  rw [← size,← bound,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (extend p hs hb test _ (sub r hr)) (hu r hr).2


/-- Charge a decreasing function on entry to the event. -/
theorem entering (p : ∀ j ∈ S, 0 ≤ q j) (hs : B ⊆ S.powerset)
    (hb : Rising S B) (test : Pays S q t B)
    (f : Finset α → ℝ) (lo : ∀ x ∈ S.powerset, 0 ≤ f x)
    (dec : ∀ x ∈ S.powerset, ∀ j ∈ S, f (insert j x) ≤ f x) :
    t*(∑ x ∈ S.powerset, if x ∈ B then f x else 0) ≤
    ∑ i ∈ S, q i * ∑ x ∈ S.powerset, (enter B x i:ℝ) * f (insert i x) := by
  have h := integrate p hs hb test (fun y => if y ∈ B then f y else 0)
    (fun y hy => by split <;> [exact lo y hy;exact le_rfl])
    (fun _ _ h => by by_contra g; simp [g] at h)
  refine h.trans_eq (sum_congr rfl fun i hi => congrArg (q i * ·) (sum_congr rfl fun x hx => ?_))
  have t1 := lo (insert i x) (mem_powerset.mpr (insert_subset hi (mem_powerset.mp hx)))
  have p1 := lo x hx
  have diff := sub_nonpos.mpr (dec x hx i hi)
  by_cases a : x ∈ B <;> by_cases b : insert i x ∈ B <;>
    simp [enter,a,b,max_eq_right diff,max_eq_left t1,max_eq_right (neg_nonpos.mpr p1)]

end Frankl.SingleFace
