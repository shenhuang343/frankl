module

public import Frankl.PairFourForced

/-!
# Every choice of the four coordinates gives a failure
-/

@[expose] public section
namespace Frankl.PairFour
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma touch16 (w : W ⊆ V) (k : #W = 4) :
    lack V (touch V W) = 1/16 := by
  rw [lack,touch_level w,k]
  norm_num

lemma touch_boundary (w : W ⊆ V) (k : #W = 4) : rim V (touch V W) = 1/4 := by
  have v := touch_cash w (fun _ => 1)
  rw [cash,dot,sum_const,nsmul_eq_mul,k] at v
  simp only [mul_one,entries] at v
  norm_num at v
  exact v

theorem touch_test (w : W ⊆ V) (k : #W = 4) (j : J ⊆ V) (u : #J = 2) :
    charge V J (touch V W) < 100*lack V (touch V W) := by
  have s : bonusSum V J (touch V W) ≤ ∑ _ ∈ J, lack V (touch V W) :=
    sum_le_sum fun i h => space_max (touch_cut V W) i (j h)
  rw [sum_const,nsmul_eq_mul,u,touch16 w k] at s
  rw [PairCore.charge,touch_boundary w k,touch16 w k]
  norm_num at s
  linarith only [s]

theorem Form.failure [Infinite α] (a : Form V A) (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    ¬FC (insert p (insert q V)) (together p q A) := by
  obtain ⟨i,h,J,j,g,W,w,k,rfl⟩ := a
  have v := gate_failure (p:=p) (q:=q)
    (by rwa [insert_erase h]) (by rwa [insert_erase h]) pq (notMem_erase i V) j g
    (touch_cut ..) (touch_test w k j g)
  rwa [insert_erase h] at v

theorem Form.level (a : Form V A) : QuarterFC.level V A = 27/32 := by
  obtain ⟨i,h,J,j,g,W,w,k,rfl⟩ := a
  have b := gate_level (notMem_erase i V) j g (touch_cut (V.erase i) W)
  rw [insert_erase h,touch_level w,k] at b
  norm_num at b
  exact b

lemma Form.fit (a : Form V A) : A ⊆ V.powerset := by
  obtain ⟨i,h,J,_,_,W,_,_,rfl⟩ := a
  have b := stack_fit i (touch_cut (V.erase i) J).fit (touch_cut (V.erase i) W).fit
  rw [insert_erase h] at b
  exact b

lemma Form.joined (a : Form V A) : Joined A := by
  obtain ⟨i,_,J,_,_,W,_,_,rfl⟩ := a
  exact gate_closed _ _ _ (touch_cut ..)


end Frankl.PairFour
