module

public import Frankl.StableCopies

/-!
# Integer counts for a prescribed bias vector
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def width (V : Finset α) := 2^(#V-1)
def bound (V : Finset α) := 2^((#V-1)^2)

omit [DecidableEq α] in
lemma width_pos (V : Finset α) : 0 < width V := by unfold width;positivity

omit [DecidableEq α] in
lemma width_le (V : Finset α) : width V ≤ bound V := by
  have t : #V-1 ≤ (#V-1)^2 := by
    rcases Nat.eq_zero_or_pos (#V-1) with a|a
    · simp [a]
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right (#V-1) (show 1 ≤ #V-1 from a)
  exact Nat.pow_le_pow_right (by decide) t

lemma incomplete_size (p : P ⊆ V.powerset) (d : ¬ FC V P) : #P ≤ width V := by
  rcases lt_or_ge #V 2 with u|u
  · have h : P ⊆ {∅} := by
      intro X x
      apply mem_singleton.mpr
      by_contra f
      have z := card_le_card (mem_powerset.mp (p x))
      exact d (DenseFC.subfamily (DenseFC.single_row (ne_empty_iff_nonempty.mp f) (by omega))
        (mem_powerset.mp (p x)) (singleton_subset_iff.mpr x))
    exact (card_le_card h).trans (by rw [card_singleton];exact width_pos V)
  have b : 2^#V = 2 * width V := by
    rw [width,mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  by_contra! k
  apply d
  apply FinerFC.whole p u
  rw [b]
  omega

lemma pay_uniform {D E : ℕ} (d : 0 < D) {u : ℤ} (g : u ≤ E) (h : -(E:ℤ) ≤ u) :
    ∃ c v : ℕ, c ≤ E ∧ v ≤ max E D ∧ (v:ℤ) - (c:ℤ)*D = u := by
  rcases le_total 0 u with f|f
  · exact ⟨0,u.toNat,by omega,by omega,by rw [Nat.cast_zero,zero_mul];omega⟩
  let R := (Finset.range (E+1)).filter fun a : ℕ => -u ≤ (a:ℤ)*D
  have w : E ∈ R := mem_filter.mpr ⟨mem_range.mpr (by omega),by
    have l : (E:ℤ) ≤ (E:ℤ)*D := le_mul_of_one_le_right (by omega) (by omega)
    omega⟩
  obtain ⟨c,b,t⟩ := exists_min_image R id ⟨E,w⟩
  obtain ⟨b₀,b₁⟩ := mem_filter.mp b
  have a : u + (c:ℤ)*D ≤ D := by
    by_contra! k
    have pos : 0 < c := by
      by_contra! n
      rw [show c = 0 by omega,Nat.cast_zero,zero_mul] at k
      omega
    have y : c-1 ∈ R := by
      refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp b₀;omega),?_⟩
      rw [Nat.cast_sub pos,Nat.cast_one,sub_mul,one_mul]
      omega
    exact (Nat.sub_lt pos (by decide)).not_ge (t _ y)
  exact ⟨c,(u+c*D).toNat,by have := mem_range.mp b₀;omega,by omega,by omega⟩

variable {z : α → ℤ} {m a : ℕ}

/-- A common integer above the target together with the number of two-unit corrections. -/
def Form (V : Finset α) (a : ℕ) (z : α → ℤ) :=
  ∃ w : ℤ, -1 ≤ w ∧ w ≤ ↑(a * width V) ∧ ∃ u : α → ℕ, ∀ i ∈ V,
    u i ≤ a*width V ∧ z i = w - 2*(u i:ℤ)

omit [DecidableEq α] in
lemma bounded_form (t : SameParity V z) (g : ∀ i ∈ V, |z i| ≤ ↑(a*width V)) : Form V a z := by
  obtain ⟨k,y,f⟩ := t
  let b : ℤ := ↑(a*width V)
  let w := b - (b-k)%2
  have n : 0 ≤ b := by unfold b;omega
  refine ⟨w,by unfold w;omega,show w ≤ b by unfold w;omega,fun i => ((w-z i)/2).toNat,fun i hi => ?_⟩
  have u : |z i| ≤ b := g i hi
  obtain ⟨l,r⟩ := abs_le.mp u
  have e := f i hi
  change ((w-z i)/2).toNat ≤ a*width V ∧ z i = w - 2*↑((w-z i)/2).toNat
  unfold w b at *
  omega



def totalCost (V : Finset α) (a : ℕ) := #V * (a+1) * width V

def budget (V : Finset α) (m a : ℕ) := #V * (a+1) * m * bound V

omit [DecidableEq α] in
lemma basic_budget (v : V.Nonempty) (g : #V ≤ m^2) :
    totalCost V a ≤ budget V m a ∧ bound V ≤ budget V m a := by
  have n := card_pos.mpr v
  have b : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e,show (0:ℕ)^2 = 0 by rfl] at g;omega
  constructor
  · exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ b) (width_le _)
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma form_cost (p : P ⊆ V.powerset) (d : ¬ FC V P) (v : V.Nonempty)
    (t : Form V a z) :
    ∃ (u : ℤ) (r : α → ℕ), -(totalCost V a:ℤ) ≤ u ∧ u ≤ totalCost V a ∧
      (∀ i ∈ V, r i ≤ totalCost V a) ∧
      ∀ j ∈ V, z j = bias P j + u + (∑ i ∈ V, (r i:ℤ)) - 2*(r j:ℤ) := by
  obtain ⟨w,g,h,y,f⟩ := t
  let r := fun i => y i + occurs P i
  have n := card_pos.mpr v
  have b := incomplete_size p d
  have l : (a+1)*width V ≤ totalCost V a := by
    rw [totalCost,mul_assoc]
    exact Nat.le_mul_of_pos_left _ n
  have m (i) (hi : i ∈ V) : r i ≤ (a+1)*width V := by
    have q : occurs P i ≤ #P := card_filter_le ..
    have k := (f _ hi).1
    unfold r
    rw [add_mul,one_mul]
    omega
  have e : (∑ i ∈ V, r i) + 1 ≤ totalCost V a + #P := by
    rcases Nat.eq_zero_or_pos #P with x|x
    · have s (i) (hi : i ∈ V) : r i ≤ a*width V := by
        have q : occurs P i ≤ #P := card_filter_le ..
        have k := (f _ hi).1
        unfold r
        omega
      have o := sum_le_sum s
      simp only [sum_const,smul_eq_mul] at o
      have k : 0 < #V * width V := Nat.mul_pos n (width_pos _)
      rw [totalCost,mul_assoc,add_mul,one_mul,mul_add]
      omega
    have o := sum_le_sum m
    simp only [sum_const,smul_eq_mul,← mul_assoc] at o
    unfold totalCost
    omega
  refine ⟨w + #P - (∑ i ∈ V, (r i:ℤ)),r,?_,?_,fun i hi => (m _ hi).trans l,fun j hj => ?_⟩
  · rw [← Nat.cast_sum]
    omega
  · rw [← Nat.cast_sum]
    rw [add_mul,one_mul] at l
    push_cast at h
    omega
  rw [(f j hj).2]
  unfold bias r occurs
  push_cast
  ring

lemma form_pay (p : P ⊆ V.powerset) (d : ¬ FC V P) (v : V.Nonempty)
    (t : Form V a z) (g : #V ≤ m^2) {D : ℕ} (l : 0 < D) (h : D ≤ bound V) :
    ∃ (c b : ℕ) (r : α → ℕ), c ≤ totalCost V a ∧ b ≤ budget V m a ∧
      (∀ i ∈ V, r i ≤ budget V m a) ∧
      ∀ j ∈ V, z j = bias P j + (b:ℤ) - (c:ℤ)*D + (∑ i ∈ V, (r i:ℤ)) - 2*(r j:ℤ) := by
  obtain ⟨u,r,e,f,b,q⟩ := form_cost p d v t
  obtain ⟨c,k,w,y,o⟩ := pay_uniform l f e
  obtain ⟨s,j⟩ := basic_budget (a:=a) v g
  refine ⟨c,k,r,w,y.trans (max_le s (h.trans j)),fun i hi => (b _ hi).trans s,fun i hi => ?_⟩
  rw [q i hi,← o]
  ring


end Frankl.SignedFC
