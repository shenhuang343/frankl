module

public import Frankl.OptimalShift
public import Frankl.TwoDegrees

/-!
# Two adjacent degrees with a shifted eigenvector
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h z : ℕ}

def Shifted (V S : Finset α) (P : CubeFamily α) (r a h z : ℕ) :=
  ∀ i ∈ V, #(P.filter (i ∈ ·)) = degreeTarget S a i ∧
    (∑ X ∈ P with i ∈ X, #((X.erase i) ∩ S)) + (if i ∈ S then r*z else 0) =
      degreeTarget S (a+z) i * h

theorem shifted_tight (u : Uniform P r) (g : Shifted V S P r a h z)
    (e : 2^r-1 = r*a+h) :
    Tight V P r (fun i => (degreeTarget S (a+z) i : ℝ)) := by
  intro i hi
  have t : ∑ X ∈ P with i ∈ X, (∑ j ∈ X.erase i, degreeTarget S (a+z) j) =
      (2^r-1)*degreeTarget S (a+z) i := by
    rw [sum_congr (rfl : P.filter (i ∈ ·) = _) (g:=fun X => r*(a+z)+#((X.erase i) ∩ S))
      (fun X x => by
        obtain ⟨y,v⟩ := mem_filter.mp x
        rw [target_sum,card_erase_of_mem v,u _ y,Nat.add_sub_cancel]),
      sum_add_distrib,sum_const,smul_eq_mul,(g i hi).1,e]
    have j := (g i hi).2
    by_cases p : i ∈ S <;> simp only [degreeTarget,p,ite_true,ite_false] at j ⊢ <;>
      linarith only [j]
  unfold neighbours
  have y := congrArg Nat.cast (α:=ℕ) (β:=ℝ) t
  push_cast [Nat.one_le_two_pow] at y
  exact y

theorem minimal_shifted [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset)
    (p : Uniform P r) (k : 3 ≤ r) (m : h < r) (e : 2^r-1 = r*a+h)
    (l : SimpleLinks V P) (o : Critical.Connected V P) (g : Shifted V S P r a h z) :
    FC V P ∧ ∀ H ⊂ P, ¬Pass (H.biUnion id) H ∧ ¬FC (H.biUnion id) H := by
  have y := (optimal_degree k e m).2.1
  have w : ∀ i ∈ V, (degreeTarget S (a+z) i:ℝ) = ↑(a+z:ℕ) ∨
      (degreeTarget S (a+z) i:ℝ) = ↑(a+z:ℕ)+1 := by
    intro i _
    by_cases x : i ∈ S <;> simp [degreeTarget,x]
  obtain ⟨b,t⟩ := adjacent (↑(a+z:ℕ):ℝ) (by exact_mod_cast (show 1 ≤ a+z by omega)) w
  exact tight_minimal v f p (by omega) t (shifted_tight p g e) o l
    (fun _ => Nat.cast_nonneg _) b



lemma sum_neighbours (p : P ⊆ V.powerset) (u : Uniform P r) (w : α → ℝ) :
    ∑ i ∈ V, neighbours P w i = ∑ i ∈ V, (#(P.filter (i ∈ ·)):ℝ)*(r*w i) := by
  have a (X : Finset α) (h : X ∈ P) :
      (∑ i ∈ X, ∑ j ∈ X.erase i, w j) = ∑ i ∈ X, r*w i := by
    rw [sum_congr rfl (show ∀ i ∈ X, (∑ j ∈ X.erase i,w j) = (∑ j ∈ X,w j)-w i
      from fun i hi => by linarith only [add_sum_erase X w hi]),
      sum_sub_distrib,sum_const,nsmul_eq_mul,u X h,← mul_sum]
    push_cast
    ring
  unfold neighbours
  rw [incidence p (fun X i => ∑ j ∈ X.erase i,w j),sum_congr rfl a,
    ← incidence p (fun _ i => r*w i)]
  simp only [sum_const,nsmul_eq_mul]

lemma high_ratio (p : P ⊆ V.powerset) (u : Uniform P r)
    (e : 2^r-1=r*a+h) (g : Shifted V S P r a h z) :
    ∑ i ∈ V, (if i ∈ S then mass r a h z else 0) = #V*((h:ℝ)*(a+z)) := by
  let w (i : α) := (degreeTarget S (a+z) i:ℝ)
  have b (i : α) (x : i ∈ V) :
      (if i ∈ S then mass r a h z else 0) =
      #(P.filter (i ∈ ·))*(r*w i) - den r*w i + (h:ℝ)*(a+z) := by
    rw [(g i x).1,den_formula e]
    by_cases k : i ∈ S <;> simp [w,mass,degreeTarget,k] <;> ring
  rw [sum_congr rfl b,sum_add_distrib,sum_sub_distrib,← sum_neighbours p u w,
    sum_const,nsmul_eq_mul]
  have t : ∀ i ∈ V, neighbours P w i = den r*w i := shifted_tight u g e
  rw [sum_congr rfl t,sub_self,zero_add]

theorem shifted_mean (p : P ⊆ V.powerset) (u : Uniform P r) (s : h < r)
    (e : 2^r-1=r*a+h) (g : Shifted V S P r a h z) :
    #P*(r+1:ℝ) = #V*meanBound r a h z := by
  have b (i : α) (x : i ∈ V) :
      (#(P.filter (i ∈ ·)):ℝ) = (a:ℝ)+(if i ∈ S then (1:ℝ) else 0) := by
    rw [(g i x).1]
    by_cases k : i ∈ S <;> simp [k,degreeTarget]
  rw [← degree_total p u,sum_congr rfl b,sum_add_distrib,sum_const,nsmul_eq_mul,
    meanBound,mul_add]
  congr 1
  have t := high_ratio p u e g
  rw [← mul_div_assoc,eq_div_iff (mass_pos s (Nat.cast_nonneg _)).ne',sum_mul]
  simpa only [ite_mul,one_mul,zero_mul] using t


end Frankl.DegreeBound
