module

public import Frankl.PairObstruction

/-!
# Tests using two or three states on each pair
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r x n : ℕ}

def binary (i j : α) : CubeFamily α := {∅,{i,j}}

lemma binary_size (i j : α) : #(binary i j) = 2 := by simp [binary]

lemma binary_bias (u : i ∈ U) :
    bias ({∅,U} : CubeFamily α) i = 0 := by
  have a : ({∅,U} : CubeFamily α).filter (i ∈ ·) = {U} := by ext Y;simp;grind
  have n : (∅:Finset α) ≠ U := by rintro rfl;exact notMem_empty _ u
  rw [bias,a,card_pair n]
  norm_num

lemma binary_balanced (d : Deletable P) (m : Mate P i j) :
    Balanced P {i,j} (binary i j) := by
  have b : BlockTest P {i,j} (binary i j) := by
    apply pair_block d m (by simp [binary,insert_subset_iff]) (by simp [binary])
    intro X x Y y
    simp only [binary,mem_insert,mem_singleton] at *
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> simp
  exact ⟨b,pair_paired d m,fun k u l v => by rw [binary,binary_bias u,
    binary_bias (pair_paired d m k u l v),add_zero]⟩

lemma choose_shape (h : Eligible V P) (a : Paired P U) (b : U ⊆ twinsOf V P)
    (w : Product23 (#U/2) x) : ∃ A, Balanced P U A ∧ #A = x := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with z|z
    · subst U
      obtain ⟨j,u,rfl⟩ := w
      have r : j = 0 := by simp at u;omega
      exact ⟨_,full_balanced a,by simp [r]⟩
    obtain ⟨i,j,m,e,u⟩ := pick_pair h a b z
    rw [half_sub_pair u e] at w
    obtain ⟨y,t,f⟩ := w.cases
    have p : U \ {i,j} ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨i,u (mem_insert_self ..),fun k => (mem_sdiff.mp k).2 (mem_insert_self ..)⟩
    obtain ⟨C,c,l⟩ := ih _ p (a.remove (pair_paired h.criterion.1 m)) (sdiff_subset.trans b) t
    have pair : ∃ B, Balanced P {i,j} B ∧ x = #B*y := by
      rcases f with f|f
      · exact ⟨_,binary_balanced h.criterion.1 m,by rwa [binary_size]⟩
      exact ⟨_,states_balanced h.criterion.1 m e,by rwa [states_size e]⟩
    obtain ⟨B,g,k⟩ := pair
    have q := g.product c disjoint_sdiff
    rw [union_sdiff_of_subset u] at q
    exact ⟨_,q,by rw [box_card disjoint_sdiff g.fit c.fit,l,k]⟩



theorem with_binary (h : Eligible V P) (a : Paired P U) (b : U ⊆ twinsOf V P)
    (k : n ≤ #U/2) (w : Product23 (#U/2-n) x) :
    ∃ A, Balanced P U A ∧ #A = 2^n*x ∧ ∀ l ∈ U, (2:ℤ)^n ∣ bias A l := by
  induction n generalizing U with
  | zero =>
    obtain ⟨A,t,e⟩ := choose_shape h a b w
    exact ⟨_,t,by simpa using e,by simp⟩
  | succ n ih =>
    have z : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,j,m,e,u⟩ := pick_pair h a b z
    rw [half_sub_pair u e,Nat.add_sub_add_right] at w
    rw [half_sub_pair u e] at k
    obtain ⟨C,c,l,r⟩ := ih (a.remove (pair_paired h.criterion.1 m)) (sdiff_subset.trans b)
      (by omega) w
    have v := binary_balanced h.criterion.1 m
    have q := v.product c disjoint_sdiff
    rw [union_sdiff_of_subset u] at q
    refine ⟨_,q,by rw [box_card disjoint_sdiff v.fit c.fit,binary_size,l,pow_succ];ring,?_⟩
    intro j' y
    by_cases g : j' ∈ ({i,j} : Finset α)
    · rw [box_bias disjoint_sdiff v.fit c.fit g,binary,binary_bias g,mul_zero]
      exact dvd_zero _
    have t := mem_sdiff.mpr ⟨y,g⟩
    rw [box_bias_right disjoint_sdiff v.fit c.fit t,binary_size,pow_succ']
    exact mul_dvd_mul (by simp) (r _ t)


end Frankl.UniversalFC
