module

public import Frankl.PairGridSizes

/-!
# The integer inequalities satisfied by a largest direction
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}
variable {x y t s b h L T : ℝ} {D E : CubeFamily α} {f : α → ℝ}

structure Record (V : Finset α) (D : CubeFamily α) (i : α) (n k l q : ℕ) : Prop where
  passes : pass n k l q = true
  half : 2*l ≤ k
  lower : lack (V.erase i) (face₀ (V.erase i) D)*2^n = ↑(k-l:ℕ)
  upper : lack (V.erase i) (face₁ i (V.erase i) D)*2^n = l
  entry : imbalance V D i*2^(n+1) = ↑(k-2*l:ℕ)
  remaining : rim (V.erase i) (face₀ (V.erase i) D)*2^n < rest n k l q

lemma split_price (h : s*2^(n+1) < q) (e : s = y+(x+t)/2)
    (w : y*2^(n+1) = ↑(k-2*l:ℕ)) (a : (edges n l:ℝ) ≤ x*2^n)
    (b : (edges n (k-l):ℝ) ≤ t*2^n) :
    (k-2*l)+edges n l+edges n (k-l) < q ∧ t*2^n < rest n k l q := by
  rw [e] at h
  rw [pow_succ] at h w
  have z : (k-2*l:ℕ)+(edges n l:ℝ)+edges n (k-l) < q := by
    linarith only [h,w,a,b]
  have p : (k-2*l)+edges n l+edges n (k-l) < q := by exact_mod_cast z
  refine ⟨p,?_⟩
  rw [rest,Nat.cast_sub (by omega : edges n l ≤ q-(k-2*l)),
    Nat.cast_sub (by omega : k-2*l ≤ q)]
  linarith only [h,w,a]

theorem record (d : Cut V D) (m : Dominant V D i) (h : #V ≤ n+1)
    (b : lack V D*2^(n+1) = k) (g : rim V D*2^(n+1) < q) :
    ∃ l, Record V D i n k l q := by
  have y := split_low d m.mem
  have z := split_high d m.mem
  have r : #(V.erase i) ≤ n := by rw [card_erase_of_mem m.mem];omega
  obtain ⟨l,_,a,_⟩ := cut_scaled z r
  have p : 0 ≤ imbalance V D i := positive d.fit d.rises m.mem
  have t := a
  rw [(sections d.fit m.mem).2] at t
  obtain ⟨u,w,v⟩ := twice b t p
  rw [← (sections d.fit m.mem).1] at w
  obtain ⟨s,e⟩ := cut_profile y r w
  have j := stack_rim (notMem_erase i V) y z
  rw [← reassemble d.fit m.mem,insert_erase m.mem] at j
  obtain ⟨o,x⟩ := split_price g j v (cut_profile z r a).2 e
  have k₁ := counts_moment (total_pos d) g (moment_upper d m.bound) p b v
    (cut_profile d h b).1
  exact ⟨l,ok u s k₁ o,u,w,a,v,x⟩


end Frankl.PairEnumeration
