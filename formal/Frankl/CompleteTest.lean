module

public import Frankl.TagLift

/-!
# A single-face characterization of Frankl-complete systems
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Marked elements lie in V. Extensions can use other labels. -/
def FC (V : Finset α) (P : CubeFamily α) : Prop :=
  ∀ F, Joined F → P ⊆ F → ∃ i ∈ V, #F ≤ 2*#(F.filter (i ∈ ·))

noncomputable def start (V : Finset α) (P : CubeFamily α) :=
  V.powerset.filter (fun X => ∀ H ∈ tests V P, X ∈ H)

lemma start_fit (V : Finset α) (P : CubeFamily α) : start V P ⊆ V.powerset := filter_subset ..

lemma start_in (hi : i ∈ V) (b : Simple V P i B) : start V P ⊆ B :=
  fun _ x => (mem_filter.mp x).2 _ (mem_tests.mpr ⟨i,hi,b⟩)

lemma start_has (p : P ⊆ V.powerset) : P ⊆ start V P := by
  intro X x
  refine mem_filter.mpr ⟨p x,fun H h => ?_⟩
  obtain ⟨_,_,z⟩ := mem_tests.mp h
  exact z.includes x

lemma start_closed (V : Finset α) (P : CubeFamily α) : Joined (start V P) := by
  intro X x Y y
  obtain ⟨a,u⟩ := mem_filter.mp x
  obtain ⟨b,v⟩ := mem_filter.mp y
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp a) (mem_powerset.mp b)),
    fun H h => ?_⟩
  obtain ⟨_,_,z⟩ := mem_tests.mp h
  exact z.closed _ (u _ h) _ (v _ h)

variable {q : α → ℝ} {d : ℝ}

lemma score_sum (q : α → ℝ) (z : ∀ i ∈ V, mark i H = mark i A + mark i B) :
    score V q H = score V q A + score V q B := by
  rw [score,score,score,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [z _ hi,mul_add]

theorem iterate [Infinite α] (p : P ⊆ V.powerset) (f : FC V P)
    (m : ∀ i ∈ V, ∃ B, Simple V P i B ∧ score V q B ≤ -d) (n : ℕ) :
    ∃ A, Joined A ∧ A ∩ V.powerset = start V P ∧
      (∀ j ∈ V, -(2:ℝ)^#V ≤ mark j A) ∧
      score V q A ≤ score V q (start V P) - n*d := by
  induction n with
  | zero =>
    exact ⟨_,start_closed V P,inter_eq_left.mpr (start_fit V P),
      fun j _ => mark_min (start_fit V P) j,by simp⟩
  | succ n ih =>
    obtain ⟨A,c,a,g,h⟩ := ih
    have s := start_has p
    rw [← a] at s
    obtain ⟨i,hi,u⟩ := f A c (s.trans inter_subset_left)
    have v : 0 ≤ mark i A := by
      rw [mark_eq,sub_nonneg]
      exact_mod_cast u
    obtain ⟨B,b,t⟩ := m _ hi
    have z := start_in hi b
    rw [← a] at z
    obtain ⟨H,k,e,w⟩ := tag c b.fit b.closed z
    refine ⟨H,k,e.trans a,fun j hj => ?_,?_⟩
    · rw [w _ hj]
      by_cases r : j = i
      · subst j
        exact le_add_of_nonneg_of_le v (mark_min b.fit i)
      exact le_add_of_le_of_nonneg (g j hj) (b.others hj r)
    rw [score_sum q w,Nat.cast_succ]
    linarith only [h,t]

lemma bounded (u : q ∈ simplex V) (g : ∀ j ∈ V, -(2:ℝ)^#V ≤ mark j A) :
    -(2:ℝ)^#V ≤ score V q A := by
  have h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (g i hi) (u.1.1 i : 0 ≤ q i)
  rw [← sum_mul,show ∑ i ∈ V, q i = 1 from u.2,one_mul] at h
  exact h

theorem excluded [Infinite α] (p : P ⊆ V.powerset) (u : q ∈ simplex V) (e : 0 < d)
    (m : ∀ i ∈ V, ∃ B, Simple V P i B ∧ score V q B ≤ -d) : ¬FC V P := by
  intro f
  obtain ⟨n,h⟩ := exists_nat_gt ((score V q (start V P)+2^#V)/d)
  obtain ⟨A,_,_,g,t⟩ := iterate p f m n
  linarith only [(div_lt_iff₀ e).mp h,bounded u g,t]

theorem certificate_suffices (p : P ⊆ V.powerset) (h : Certificate V P) : FC V P := by
  obtain ⟨q,u,f⟩ := h
  have j : ∑ i ∈ V, q i = 1 := u.2
  exact fun _ c s => abundant p (fun i _ => u.1.1 i) (by rw [j];norm_num) f c s

/-- An unlimited supply of fresh labels makes the extension quantifier
independent of the size of the ambient type. -/
theorem iff_certificate [Infinite α] (p : P ⊆ V.powerset) (v : V.Nonempty) :
    FC V P ↔ Certificate V P := by
  refine ⟨fun h => ?_,certificate_suffices p⟩
  by_contra f
  obtain ⟨_,u,_,e,m⟩ := alternative p v f
  exact excluded p u e m h

theorem iff_negative [Infinite α] (p : P ⊆ V.powerset) (v : V.Nonempty) :
    ¬FC V P ↔ ∃ q ∈ simplex V, ∃ d : ℝ, 0 < d ∧
      ∀ i ∈ V, ∃ B, Simple V P i B ∧ score V q B ≤ -d := by
  refine ⟨fun f => alternative p v fun h => f (certificate_suffices p h),?_⟩
  rintro ⟨_,u,_,e,m⟩
  exact excluded p u e m

end Frankl.SingleFace
