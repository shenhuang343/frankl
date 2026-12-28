module

public import Frankl.FullCriterion

/-!
# Directed variation on an interval of heights
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

theorem integrate_signed {β : Type*} (A : Finset β) (w f : β → ℝ) {b M : ℝ}
    (lo : ∀ x ∈ A, 0 ≤ w x) (hi : ∀ x ∈ A, w x ≤ M)
    (hm : 0 ≤ M)
    (level : ∀ t : ℝ, 0 < t → t ≤ M →
      ∑ x ∈ A with t ≤ w x, f x ≤ b) :
    ∑ x ∈ A, w x * f x ≤ M*b := by
  let B := insert M (A.image w)
  have nonneg : ∀ t ∈ B, 0 ≤ t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|u
    · exact hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    exact lo _ hx
  have small : ∀ t ∈ B, t ≤ M := by
    intro t ht
    rcases mem_insert.mp ht with rfl|u
    · exact le_rfl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    exact hi _ hx
  obtain ⟨u,hu,step,_⟩ := step_widths B nonneg
  have eq : (∑ r ∈ B, u r) = M := by
    have q := step M (mem_insert_self ..)
    exact (sum_congr rfl (fun _ y => (ite_eq_left (small _ y)).symm)).trans q
  calc
    _ = ∑ r ∈ B, u r * ∑ x ∈ A with r ≤ w x, f x := by
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      conv_lhs => lhs; rw [← step (w x) (mem_insert_of_mem (mem_image_of_mem w hx))]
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
    _ = M*b := by rw [eq]


variable {a b x r t ρ θ : ℝ}

lemma segment_bound (s : a ≤ b) (x : ℝ) :
    0 ≤ min x b-min x a ∧ min x b-min x a ≤ b-a := by
  rcases le_total x a with h|h
  · rw [min_eq_left h,min_eq_left (h.trans s),sub_self]
    exact ⟨le_rfl,sub_nonneg.mpr s⟩
  rw [min_eq_right h]
  exact ⟨sub_nonneg.mpr (le_min h s),sub_le_sub (min_le_right ..) le_rfl⟩

lemma in_segment (p : 0 < r) (q : r ≤ b-a) :
    r ≤ min x b-min x a ↔ r+a ≤ x := by
  rcases le_total x a with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : x ≤ b),sub_self]
    exact iff_of_false (by linarith) (by linarith)
  rw [min_eq_right h,le_sub_iff_add_le,le_min_iff]
  exact and_iff_left (by linarith)

noncomputable def height (A : CubeFamily α) (t : ℝ) :=
  ∑ X ∈ A, min 1 (t*#(gens A X))

lemma sum_cap (p : A ⊆ V.powerset) (ht : 0 ≤ t) :
    ∑ Y ∈ V.powerset, capped A t Y = height A t := by
  rw [by_class p _ fun _ z => by simp [capped,absent z,min_eq_left ht]]
  exact sum_congr rfl fun _ x => cap_mass x t

noncomputable def level (V : Finset α) (A : CubeFamily α) (t : ℝ) :=
  V.powerset.filter fun Y => t ≤ w A Y

def ExpandsOn (V : Finset α) (A : CubeFamily α) (a b ρ θ : ℝ) : Prop :=
  ∀ t : ℝ, a < t → t ≤ b →
    ρ*#(level V A t) + θ + 2*Frankl.F #(level V A t) ≤ (#V:ℝ)*#(level V A t)

theorem across (c : Closed A) (p : A ⊆ V.powerset) (sa : 0 ≤ a) (s : a ≤ b)
    (q : ExpandsOn V A a b ρ θ) :
    ρ*(height A b-height A a)+θ*(b-a) ≤
      varSum V (capped A b) - varSum V (capped A a) := by
  let W (Y : Finset α) := capped A b Y-capped A a Y
  let L (Y : Finset α) := ρ+2*(#Y:ℝ)-#V
  have g : ∑ Y ∈ V.powerset, W Y * L Y ≤ (b-a)*(-θ) := by
    apply integrate_signed V.powerset W L
      (fun Y _ => (segment_bound s (w A Y)).1)
      (fun Y _ => (segment_bound s (w A Y)).2) (sub_nonneg.mpr s)
    intro r hr rb
    have eq : (V.powerset.filter fun Y => r ≤ W Y) = level V A (r+a) := by
      ext Y
      simp only [W,capped,in_segment hr rb,level,mem_filter]
    rw [eq]
    have f := q (r+a) (by linarith) (by linarith)
    have h := (upper_level (V:=V) c (by linarith : 0 < r+a)).1
    have e : (∑ X ∈ level V A (r+a), (#X:ℝ)) ≤ Frankl.F #(level V A (r+a)) := by
      exact_mod_cast h.total_size
    unfold L
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    linarith only [e,f]
  rw [← sum_cap p sa,← sum_cap p (sa.trans s),varSum,varSum,variation,variation]
  have k : (∑ Y ∈ V.powerset, W Y * L Y) =
      ρ*((∑ Y ∈ V.powerset, capped A b Y)-(∑ Y ∈ V.powerset, capped A a Y)) -
      ((∑ Y ∈ V.powerset, ((#V:ℝ)-2*#Y)*capped A b Y)-
        (∑ Y ∈ V.powerset, ((#V:ℝ)-2*#Y)*capped A a Y)) := by
    rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    unfold W L
    exact sum_congr rfl fun _ _ => by ring
  linarith only [k,g]


end Frankl.LevelGap
