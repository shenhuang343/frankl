module

public import Frankl.RoundPaths

/-!
# A small set meeting all large forward neighborhoods
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {p : ℝ} {s : ℕ}

noncomputable def expected (p : ℝ) (T : α → Finset α) (U V : Finset α) : ℝ :=
  p*#U + ∑ i ∈ V, (1-p)^#(U ∩ T i)

lemma expected_split (a : j ∉ U) (p : ℝ) (T : α → Finset α) (V : Finset α) :
    expected p T (insert j U) V =
      p*(1+expected p T U (V.filter fun i => j ∉ T i))+(1-p)*expected p T U V := by
  have e : ∑ i ∈ V, (1-p)^#(insert j U ∩ T i) =
      p * (∑ i ∈ V with j ∉ T i, (1-p)^#(U ∩ T i)) +
      (1-p)*(∑ i ∈ V, (1-p)^#(U ∩ T i)) := by
    rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases x : j ∈ T i
    · rw [insert_inter_of_mem x,card_insert_of_notMem (fun b => a (mem_inter.mp b).1),
        pow_succ',ite_eq_right (not_not.mpr x)]
      ring
    rw [insert_inter_of_notMem x,ite_eq_left x]
    ring
  unfold expected
  rw [e,card_insert_of_notMem a]
  push_cast
  ring

theorem partial_hit (g : 0 ≤ p) (u : p ≤ 1) (T : α → Finset α) (U V : Finset α) :
    ∃ S ⊆ U, (#S:ℝ)+#(V.filter fun i => Disjoint S (T i)) ≤ expected p T U V := by
  induction U using Finset.induction_on generalizing V with
  | empty => exact ⟨∅,Subset.rfl,by simp [expected]⟩
  | @insert j U o ih =>
    let K := V.filter fun i => j ∉ T i
    rw [expected_split o]
    by_cases l : expected p T U V ≤ 1+expected p T U K
    · obtain ⟨S,a,b⟩ := ih V
      refine ⟨S,a.trans (subset_insert ..),b.trans ?_⟩
      linarith only [mul_le_mul_of_nonneg_left l g]
    obtain ⟨S,a,b⟩ := ih K
    have e : V.filter (fun i => Disjoint (insert j S) (T i)) =
        K.filter (fun i => Disjoint S (T i)) := by
      simp only [K,filter_filter,disjoint_insert_left]
    refine ⟨insert j S,insert_subset_insert j a,?_⟩
    rw [e,card_insert_of_notMem (fun x => o (a x))]
    push_cast
    linarith only [b,mul_le_mul_of_nonneg_left (le_of_not_ge l) (sub_nonneg.mpr u)]

lemma few_hits (g : 0 ≤ p) (u : p ≤ 1) (T : α → Finset α)
    (f : ∀ i ∈ V, T i ⊆ V) (h : ∀ i ∈ V, i ∈ T i) (s : ℕ) :
    ∃ S ⊆ V, (#S:ℝ) ≤ (p+(1-p)^s)*#V ∧
      ∀ i ∈ V, s < #(T i) → ∃ j ∈ T i, j ∈ S := by
  let L := V.filter fun i => s < #(T i)
  obtain ⟨S,a,b⟩ := partial_hit g u T V L
  let Z := L.filter fun i => Disjoint S (T i)
  have y : L ⊆ V := filter_subset ..
  refine ⟨S ∪ Z,union_subset a ((filter_subset ..).trans y),?_,?_⟩
  · have c : (#(S ∪ Z):ℝ) ≤ (#S:ℝ)+#Z := by exact_mod_cast card_union_le S Z
    refine c.trans (b.trans ?_)
    rw [expected,add_mul]
    apply add_le_add_right
    have e : ∑ i ∈ L, (1-p)^#(V ∩ T i) ≤ ∑ _i ∈ L, (1-p)^s := by
      refine sum_le_sum fun i v => ?_
      rw [inter_eq_right.mpr (f _ (y v))]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr u) (by linarith) (mem_filter.mp v).2.le
    rw [sum_const,nsmul_eq_mul,mul_comm ((#L):ℝ)] at e
    exact e.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card y)
      (pow_nonneg (sub_nonneg.mpr u) _))
  intro i x t
  by_cases l : Disjoint S (T i)
  · exact ⟨i,h i x,mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,t⟩,l⟩)⟩
  obtain ⟨j,b',a'⟩ := not_disjoint_iff.mp l
  exact ⟨j,a',mem_union_left _ b'⟩



lemma missed {a t : ℕ} (z : 0 < a) (u : a ≤ 2^t) :
    (1-1/(a:ℝ))^(a*t) ≤ 1/a := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast z
  have r : (0:ℝ) < a := by linarith
  have p : (0:ℝ) ≤ 1-1/a := sub_nonneg.mpr ((div_le_iff₀ r).mpr (by linarith))
  have b : (2:ℝ) ≤ (1+1/(a:ℝ))^a := by
    have k := one_add_mul_le_pow (a:=1/(a:ℝ)) (by linarith [one_div_pos.mpr r]) a
    rwa [mul_one_div,div_self r.ne',one_add_one_eq_two] at k
  have l : (1-1/(a:ℝ))^a*2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left b (pow_nonneg p _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg p (by positivity))
      (by nlinarith only [sq_nonneg (1/(a:ℝ))])
  have x := pow_le_one₀ (mul_nonneg (pow_nonneg p _) (by norm_num)) l (n:=t)
  rw [pow_mul,le_div_iff₀ r]
  rw [mul_pow] at x
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast u : (a:ℝ) ≤ 2^t)
    (pow_nonneg (pow_nonneg p _) _)).trans x

theorem cover_sites (M : α → α → ℝ) (V : Finset α)
    {a t : ℕ} (z : 0 < a) (u : a ≤ 2^t) :
    ∃ S ⊆ V, a * #S ≤ 2 * #V ∧
      ∀ i ∈ V, a*t < #(sites V M i (a*t)) → ∃ j ∈ sites V M i (a*t), j ∈ S := by
  have b : (1:ℝ) ≤ a := by exact_mod_cast z
  have h : (0:ℝ) < a := by linarith
  obtain ⟨S,v,g,y⟩ := few_hits (V:=V) (by positivity : (0:ℝ) ≤ 1/a)
    ((div_le_iff₀ h).mpr (by linarith)) (fun i => sites V M i (a*t))
    (fun _ c => sites_in c _ _) (fun _ _ => starts ..) (a*t)
  refine ⟨S,v,?_,y⟩
  have e := g.trans (mul_le_mul_of_nonneg_right (add_le_add_right (missed z u) (1/(a:ℝ)))
    (Nat.cast_nonneg #V))
  have l := mul_le_mul_of_nonneg_left e h.le
  rw [← mul_assoc,mul_add,mul_one_div,div_self h.ne',one_add_one_eq_two] at l
  exact_mod_cast l


end Frankl.FiniteThreshold
