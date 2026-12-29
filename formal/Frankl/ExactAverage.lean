module

public import Frankl.RealizedCritical

/-!
# Sharpness and the least upper bound of non-FC average degrees
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound Critical

variable {α : Type} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {r : ℕ}

noncomputable def mean (P : CubeFamily α) (r : ℕ) :=
  (#P:ℝ)*(r+1:ℝ)/(#(P.biUnion id):ℝ)

def nonFCMeans (r : ℕ) : Set ℝ :=
  {t | ∃ (α : Type) (_ : DecidableEq α) (_ : Infinite α) (P : CubeFamily α),
    (P.biUnion id).Nonempty ∧ SimpleLinks (P.biUnion id) P ∧ Uniform P r ∧
      ¬ FC (P.biUnion id) P ∧ t=mean P r}

noncomputable def target (r : ℕ) := cutValue (r+1:ℝ) (den r)

lemma strict_upper (z : 6 ≤ r) (d : (r+1)*r ∣ 2*(2^r-1))
    {t : ℝ} (h : t ∈ nonFCMeans r) : t < target r := by
  obtain ⟨α,_,_,P,v,l,f,w,rfl⟩ := h
  have p : P ⊆ (P.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨X,x,hi⟩
  rw [mean,div_lt_iff₀ (by exact_mod_cast card_pos.mpr v),target,mul_comm (cutValue ..)]
  exact lt_of_not_ge fun m => w (divisible_complete v p l f z d m)

variable {q : Index} [Infinite α]

theorem Realization.deletion (u : Realization q V P) (a : Good q)
    (g : q.k = (r:ℝ)+1) (e : q.D=den r) (h : X ∈ P) :
    target r-((r:ℝ)+1)/#V ∈ nonFCMeans r := by
  have s := u.support_erase a X
  have b := (u.minimal a g e).2 _ (erase_ssubset h)
  refine ⟨α,inferInstance,inferInstance,P.erase X,s.symm ▸ u.inhabited,?_,
    fun Y y => u.uniform g _ (mem_of_mem_erase y),b.2,?_⟩
  · rw [s]
    exact u.restrict (erase_subset ..)
  have n : (0:ℝ) < #V := by exact_mod_cast card_pos.mpr u.inhabited
  have x : (#(P.erase X):ℝ)+1=#P := by exact_mod_cast card_erase_add_one h
  have k := u.average a
  rw [g,e,← x] at k
  rw [mean,s,target,eq_div_iff n.ne',sub_mul,div_mul_cancel₀ _ n.ne']
  linarith only [k]

theorem approximants (z : 6 ≤ r) (d : (r+1)*r ∣ 2*(2^r-1)) (m : ℕ) :
    ∃ (α : Type) (_ : DecidableEq α) (_ : Infinite α) (P : CubeFamily α),
      m ≤ #(P.biUnion id) ∧ (P.biUnion id).Nonempty ∧ Uniform P r ∧
      SimpleLinks (P.biUnion id) P ∧ Connected (P.biUnion id) P ∧ mean P r=target r ∧
      FC (P.biUnion id) P ∧
      (∀ H ⊂ P, ¬FC (H.biUnion id) H) ∧
      (∀ X ∈ P, (P.erase X).biUnion id=P.biUnion id) ∧
      target r-((r:ℝ)+1)/#(P.biUnion id) ∈ nonFCMeans r := by
  obtain ⟨b,v,_,_,a,g,e⟩ := choices z d
  obtain ⟨α,j,i,V,P,h,⟨u⟩⟩ := Realization.exists a (m+1)
  obtain ⟨X,x⟩ := u.nonempty a
  have y := u.minimal a g e
  refine ⟨α,j,i,P,?_⟩
  rw [u.support a]
  refine ⟨by omega,u.inhabited,u.uniform g,u.linear,u.connected,?_,y.1,
    fun H t => (y.2 H t).2,fun Z _ => u.support_erase a Z,u.deletion a g e x⟩
  rw [mean,u.support a,target,div_eq_iff (by exact_mod_cast (card_pos.mpr u.inhabited).ne'),
    mul_comm (cutValue ..),← g,← e]
  exact u.average a

theorem exact_average (z : 6 ≤ r) (d : (r+1)*r ∣ 2*(2^r-1)) :
    IsLUB (nonFCMeans r) (target r) := by
  refine ⟨fun _ h => (strict_upper z d h).le,?_⟩
  intro t ht
  by_contra! l
  obtain ⟨m,u⟩ := exists_nat_gt (((r:ℝ)+1)/(target r-t))
  obtain ⟨α,j,i,P,h,v,_,_,_,_,_,_,_,x⟩ := approximants z d m
  have y : ((r:ℝ)+1)/(target r-t) < #(P.biUnion id) :=
    u.trans_le (by exact_mod_cast h)
  have b := (div_lt_iff₀ (sub_pos.mpr l)).mp y
  have c : ((r:ℝ)+1)/#(P.biUnion id)<target r-t := by
    rw [div_lt_iff₀ (by exact_mod_cast card_pos.mpr v),mul_comm]
    exact b
  exact (not_le.mpr (lt_sub_comm.mp c)) (ht x)

theorem exact_seven : IsLUB (nonFCMeans 6) (95025/9068) := by
  rw [show (95025:ℝ)/9068=target 6 by norm_num [target,cutValue,den]]
  exact exact_average (by decide) (by decide)

theorem exact_nineteen : IsLUB (nonFCMeans 18) (1053461539790709/72335739415) := by
  rw [show (1053461539790709:ℝ)/72335739415=target 18 by norm_num [target,cutValue,den]]
  exact exact_average (by decide) (by decide)

end Frankl.FourLevels
