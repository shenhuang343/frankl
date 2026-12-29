module

public import Frankl.CentralLevels

/-!
# The four weights are feasible throughout the central arithmetic family
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {q : Index}

structure Good (q : Index) : Prop where
  size : 3 ≤ q.h
  pos : 1 ≤ q.u
  integral : ∃ b v : ℕ, q.h = 2*b+1 ∧ q.u = v

lemma Good.hpos (a : Good q) : 0 < q.h := by linarith only [a.size]

lemma Good.k (a : Good q) : 7 ≤ q.k := by
  rw [Index.k];linarith only [a.size]

lemma Good.big (a : Good q) : 9 ≤ q.A := by
  rw [Index.A]
  nlinarith only [a.size,a.pos]

lemma Good.degree (a : Good q) : 10 ≤ q.a := by
  rw [Index.a];nlinarith only [a.k,a.size,a.pos]

lemma Good.F (a : Good q) : 72 ≤ q.F := by
  rw [Index.F];nlinarith only [a.k,a.big]

lemma Good.J (a : Good q) : 1 ≤ q.J := by
  rw [Index.J]
  have b : 81 ≤ q.A^2 := by nlinarith only [a.big]
  nlinarith only [b,a.k,mul_le_mul a.k b (by norm_num) (by linarith only [a.k])]

lemma Good.x (a : Good q) : 10*(q.F+1) ≤ q.x := by
  rw [Index.x,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [a.F])
  exact le_add_of_le_of_nonneg a.degree (div_nonneg
    (by rw [Index.l];linarith only [a.big]) a.hpos.le)

lemma Good.ints (a : Good q) :
    (∃ m : ℤ, q.l = m) ∧ (∃ n : ℤ, q.m = n) ∧ ∃ i : ℤ, q.h = i := by
  obtain ⟨b,v,h,u⟩ := a.integral
  refine ⟨⟨(2*(b:ℤ)+1)*v+b,?_⟩,⟨(2*(b:ℤ)+1)*v+b+v+1,?_⟩,⟨2*(b:ℤ)+1,?_⟩⟩ <;>
    simp only [Index.m,Index.l,Index.A,h,u,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      Int.cast_one,Int.cast_ofNat] <;> ring

lemma Good.valid (a : Good q) : q.plan.Valid := by
  have b : 0 < q.x := by linarith only [a.x,a.F]
  obtain ⟨l,m,h⟩ := a.ints
  refine ⟨b,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [Index.plan];linarith only [a.F]
  · intro s hs
    rcases hs with rfl|rfl
    · simpa [Plan.t,Index.plan] using l
    simpa [Plan.t,Index.plan] using m
  · intro s _
    simpa [Plan.L,Index.plan] using h
  · intro s hs
    rcases hs with rfl|rfl
    · rw [q.shift,q.U₀ a.hpos];constructor <;> linarith only [a.F]
    rw [q.shift,q.U₁ a.hpos];constructor <;> linarith only [a.F]
  · have d : 0 ≤ (q.k-1)*q.x := mul_nonneg (by linarith only [a.k]) b.le
    have p : 0 ≤ (q.h-1)*q.F :=
      mul_nonneg (by linarith only [a.size]) (by linarith only [a.F])
    dsimp only [Index.plan,Plan.G,Plan.T,Plan.L]
    linarith only [d,p,a.hpos]
  · change q.plan.G 0-2*q.x-1 ≤ q.plan.unitPay+q.x^2
    exact sub_nonneg.mp ((mul_nonneg (sq_nonneg _)
      (by linarith only [a.F] : 0 ≤ q.F+1)).trans_eq (q.low a.hpos).symm)
  · change q.plan.unitPay+(q.x+q.F)^2 ≤ q.plan.W
    have g := mul_nonneg (sq_nonneg q.F) (by linarith only [a.F] : 0 ≤ q.F-1)
    linarith only [q.high a.hpos,g]
  rw [q.U₀ a.hpos,q.U₁ a.hpos]
  dsimp only [Index.plan]
  nlinarith only [a.F]

noncomputable def Index.fraction (q : Index) :=
  ((q.h+1)*(2*q.u+1)*q.J-2*q.h*q.A)/(2*(q.h+1)*q.J)

noncomputable def cutValue (k D : ℝ) :=
  D/(k-1)-(k-1)/(k+1)*(k*D)/(4*D^2-k)

lemma Good.kpos (a : Good q) : 0 < q.k := by linarith only [a.k]

lemma Good.jpos (a : Good q) : 0 < q.J := by linarith only [a.J]

lemma Good.threshold (a : Good q) :
    cutValue q.k q.D = q.k*q.fraction := by
  have h := a.hpos
  have j := a.jpos
  have k := a.kpos
  have y : 4*q.D^2-q.k = q.k*q.J := by rw [Index.D,Index.J];ring
  rw [cutValue,y,Index.D,Index.fraction,show q.k-1 = 2*q.h by rw [Index.k];ring,
    show q.k+1 = 2*(q.h+1) by rw [Index.k];ring]
  field_simp
  unfold Index.A
  ring

lemma Good.rate (a : Good q) : 0 < q.plan.rate := by
  have x : 0 < 2*q.h := by linarith only [a.size]
  have g : 0 < (q.h+1)^2 := pow_pos (by linarith only [a.size]) _
  have l : 0 < q.F^2-1 := by nlinarith only [a.F]
  exact pos_of_mul_pos_right ((q.total_rate a.hpos).trans_gt
    (mul_pos (mul_pos g l) a.jpos)) x.le

lemma Good.bill (a : Good q) : q.plan.bill = q.fraction*q.plan.rate := by
  have x := a.hpos
  have y := a.jpos
  rw [Index.fraction,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show (4:ℝ)*q.h ≠ 0 by positivity)
  have b := congrArg (fun t => 2*(q.h+1)*q.J*t) (q.total_bill x)
  have c := congrArg (fun t => 2*((q.h+1)*(2*q.u+1)*q.J-2*q.h*q.A)*t) (q.total_rate x)
  linarith only [b,c]

theorem Good.sufficient {r a h : ℕ} (v : V.Nonempty) (s : P ⊆ V.powerset)
    (l : SimpleLinks V P) (f : Uniform P r)
    (w : Good q) (g : q.k = r+1) (u : q.a = (a:ℝ)) (e : q.h = (h:ℝ)) (d : q.D = den r)
    (m : #V*cutValue (r+1:ℝ) (den r) ≤ #P*(r+1:ℝ)) : FC V P := by
  have z : 3 ≤ r := by
    have b : (3:ℝ) ≤ r := by linarith only [w.k,g]
    exact_mod_cast b
  refine complete v s l f z w.valid
    (by dsimp only [Index.plan];linarith only [w.x,w.F]) (a:=a) (h:=h) g u e d ?_
  rw [← g,← d,w.threshold] at m
  have y : #V*q.fraction ≤ (#P:ℝ) := by
    apply le_of_mul_le_mul_left _ w.kpos
    linarith only [m]
  rw [w.bill,← mul_assoc]
  exact mul_le_mul_of_nonneg_right y w.rate.le

end Frankl.FourLevels
