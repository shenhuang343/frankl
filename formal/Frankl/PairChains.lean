module

public import Frankl.BlockTests

/-!
# Odd tests and full blocks on any selection of pairs
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def states (i j : α) : CubeFamily α := {∅,{i},{i,j}}

lemma states_closed (i j : α) : Joined (states i j) := by
  intro X x Y y
  simp only [states,mem_insert,mem_singleton] at *
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;>
    simp

lemma states_size (e : i ≠ j) : #(states i j) = 3 := by
  have f : ({i} : Finset α) ≠ {i,j} := fun g => by
    have t := congrArg card g
    rw [card_pair e,card_singleton] at t
    omega
  simp [states,f]

lemma states_part (d : Deletable P) (m : Mate P i j) :
    BlockTest P {i,j} (states i j) := by
  apply pair_block d m _ (by simp [states]) (states_closed i j)
  simp [states,insert_subset_iff]

lemma states_value (e : i ≠ j) {l : α} (u : l ∈ ({i,j} : Finset α)) :
    bias (states i j) l = if l = i then 1 else -1 := by
  rw [bias,states_size e]
  by_cases p : l = i
  · subst l
    have k : (states i j).filter (i ∈ ·) = {{i},{i,j}} := by ext; simp [states]; grind
    have f : ({i} : Finset α) ≠ {i,j} := fun g => by
      have t := congrArg card g
      rw [card_pair e,card_singleton] at t
      omega
    rw [k]
    norm_num [f]
  have l' := mem_singleton.mp ((mem_insert.mp u).resolve_left p)
  subst l
  have k : (states i j).filter (j ∈ ·) = {{i,j}} := by ext; simp [states]; grind
  rw [k,ite_eq_right p]
  norm_num

lemma states_balanced (d : Deletable P) (m : Mate P i j) (e : i ≠ j) :
    Balanced P {i,j} (states i j) := by
  apply pair_balanced d m (states_part d m)
  rw [states_value e (mem_insert_self ..),states_value e (mem_insert_of_mem (mem_singleton_self j))]
  simp [Ne.symm e]

theorem odd_test (h : Eligible V P) (a : Paired P U) (b : U ⊆ twinsOf V P) :
    ∃ B, Balanced P U B ∧ Odd #B := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with w|w
    · subst U
      exact ⟨_,full_balanced a,by simp⟩
    obtain ⟨i,j,m,e,u⟩ := pick_pair h a b w
    have p : U \ {i,j} ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨i,u (mem_insert_self ..),fun z => (mem_sdiff.mp z).2 (mem_insert_self ..)⟩
    obtain ⟨C,c,o⟩ := ih _ p (a.remove (pair_paired h.criterion.1 m)) (sdiff_subset.trans b)
    have y := states_balanced h.criterion.1 m e
    have t := c.product y disjoint_sdiff.symm
    rw [sdiff_union_of_subset u] at t
    refine ⟨_,t,?_⟩
    rw [box_card disjoint_sdiff.symm c.fit y.fit,states_size e]
    exact o.mul (by decide)


end Frankl.NeutralFC
