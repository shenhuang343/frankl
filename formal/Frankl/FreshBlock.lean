module

public import Frankl.FreeDirection

/-!
# Independent increasing sections on fresh coordinates
-/

@[expose] public section
namespace Frankl.FullRows
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma increase (hi : i ∉ V) (hj : j ∉ insert i V)
    (a : Good V A) (b : High V B) :
    let J := insert j (insert i V)
    let D := stack j (stack i A A) (stack i A A)
    let L := stack j ∅ (stack i B V.powerset)
    Good J D ∧ High J L ∧ #D = 4*#A ∧
    #(inside J D) = 4*#(inside V A) ∧
    #L = #B + 2^#V ∧
    #(inside J D ∩ L) = #(inside V A ∩ B)+#(inside V A) := by
  have u := a.free hi
  have p := High.build hi b (all_high V) b.1
  have k := high V A
  have d := high (insert i V) (stack i A A)
  refine ⟨u.free hj,High.build hj (empty_high _) p (empty_subset _),?_,?_,?_,?_⟩
  · rw [stack_size hj u.fit u.fit,stack_size hi a.fit a.fit]
    omega
  · rw [stacked u.fit u.fit hj,inter_self,stack_size hj d.1 d.1,
      stacked a.fit a.fit hi,inter_self,stack_size hi k.1 k.1]
    omega
  · rw [stack_size hj (empty_high _).1 p.1,card_empty,zero_add,
      stack_size hi b.1 (all_high _).1, card_powerset]
  rw [stacked u.fit u.fit hj,inter_self,meet_stack hj d.1 d.1 (empty_high _).1 p.1,
    inter_empty,stack_size hj (empty_high _).1 (inter_subset_right.trans p.1),
    card_empty,zero_add,stacked a.fit a.fit hi,inter_self,
    meet_stack hi k.1 k.1 b.1 (all_high _).1,inter_eq_left.mpr k.1,
    stack_size hi (inter_subset_left.trans k.1) k.1]

variable {r t a x : ℕ} {D L : CubeFamily ℕ}

structure Block (r t a x : ℕ) (D L : CubeFamily ℕ) : Prop where
  left : Good (range (r+2*t)) D
  right : High (range (r+2*t)) L
  count : #D = 4^t*a
  top : #(inside (range (r+2*t)) D) = 4^t*x
  third : 3*#L + 2^r = 4^t*2^r
  shared : 3*#(inside (range (r+2*t)) D ∩ L) + x = 4^t*x

lemma capacity (r t : ℕ) : 2^#(range (r+2*t)) = 4^t*2^r := by
  rw [card_range,pow_add,pow_mul,mul_comm]
  rfl

theorem Block.next (d : Block r t a x D L) :
    ∃ U W, Block r (t+1) a x U W := by
  have h : r+2*t ∉ range (r+2*t) := by simp
  have j : r+2*t+1 ∉ insert (r+2*t) (range (r+2*t)) := by simp
  have ⟨p,q,m,u,b,k⟩ := increase h j d.left d.right
  rw [← range_add_one,← range_add_one] at p q u k
  rw [capacity] at b
  have e : r+2*(t+1) = r+2*t+1+1 := by omega
  rw [← e] at p q u k
  refine ⟨_,_,p,q,?_,?_,?_,?_⟩
  · rw [m,d.count,pow_succ]
    ring
  · rw [u,d.top,pow_succ]
    ring
  · have w := d.third
    rw [b,pow_succ,mul_comm (4^t) 4,mul_assoc]
    omega
  have w := d.shared
  rw [k,d.top,pow_succ,mul_comm (4^t) 4,mul_assoc]
  omega

theorem blocks (p : Good (range r) D) (t : ℕ) :
    ∃ U W, Block r t #D #(inside (range r) D) U W := by
  induction t with
  | zero =>
    refine ⟨D,∅,?_,empty_high _,?_,?_,?_,?_⟩
    · simpa using p
    all_goals simp
  | succ t ih =>
    obtain ⟨U,W,h⟩ := ih
    exact h.next


theorem advance (p : Good (range r) D) (limit : 5*#(inside (range r) D) ≤ 2^r) (t : ℕ) :
    ∃ k P, r ≤ k ∧ Good (range k) P ∧
      2^k = 2*4^t*2^r ∧
      3*#P+2^r = 3*4^t*#D+4^t*2^r ∧
      5*#(inside (range k) P) ≤ 2^k := by
  obtain ⟨U,W,q⟩ := blocks p t
  have j : r+2*t ∉ range (r+2*t) := by simp
  have m := q.third
  have pos : 0 < 2^r := by positivity
  have z := q.left.adjoin j q.right (by rw [capacity];omega)
  have c : 2^(r+2*t+1) = 2*4^t*2^r := by
    have d := capacity r t
    rw [card_range] at d
    rw [pow_succ,d]
    ring
  rw [← range_add_one] at z
  refine ⟨_,_,by omega,z,c,?_,?_⟩
  · rw [stack_size j q.left.fit q.right.1,q.count,mul_assoc]
    omega
  rw [range_add_one,stacked q.left.fit q.right.1 j,complete q.right,
    stack_size j (inter_subset_left.trans (high _ U).1) q.right.1,c]
  have w := q.shared
  have v := Nat.mul_le_mul_left (4^t) limit
  rw [mul_left_comm] at v
  rw [mul_assoc 2 (4^t)]
  omega

end Frankl.FullRows
