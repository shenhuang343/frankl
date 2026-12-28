module

public import Frankl.ThreeRoles

/-!
# Integer solutions at the smallest possible maximum degree
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Role
variable {r a h : ℕ} {g : α → Role}

lemma Params.shift (p : Params r a h) : 0 ≤ (r:ℝ)-h-1 := by
  have b : (h:ℝ)+1 ≤ r := by exact_mod_cast p.upper
  linarith

lemma Params.apos (p : Params r a h) : 0 < (a:ℝ) := by
  exact_mod_cast (show 0 < a by have := p.amin;omega)

lemma Params.gpos (p : Params r a h) : 1 ≤ r*a-(r-h-1) := by
  have e := Nat.mul_le_mul_left r p.amin
  have t := p.big
  omega

lemma morris_witness (p : Params r a h) (u : Uniform P r) (b : Pattern V P r a h g)
    (f : P ⊆ V.powerset) (l : SimpleLinks V P) (hi : i ∈ V) :
    let G := r*a-(r-h-1)
    let w := assign g ((a+1)*G) (a*G) a
    0 ≤ netScore V P w i := by
  dsimp only
  let G := r*a-(r-h-1)
  let w := assign g ((a+1)*G) (a*G) a
  let B := r*(a:ℝ)-((r:ℝ)-h-1)
  have k : (G:ℝ) = B := by
    have e := p.gpos
    have z := p.upper
    rw [Nat.cast_sub (show r-h-1 ≤ r*a by omega),Nat.cast_sub (show 1 ≤ r-h by omega),
      Nat.cast_sub z.le,Nat.cast_mul,Nat.cast_one]
  have v : (fun j => (w j:ℝ)) = assign g (((a:ℝ)+1)*B) (a*B) a := by
    funext j
    cases q : g j <;> simp [w,assign,q,k]
  have c : Original V P (fun j => (w j:ℝ)) := by
    rw [original_iff f l u (by have := p.big;omega) (fun j => Nat.cast_nonneg _),v]
    intro j hj
    apply sub_nonneg.mp
    have y : (w j:ℝ) = assign g (((a:ℝ)+1)*B) (a*B) a j := congrFun v j
    rw [y,margins p u b hj]
    cases q : g j <;> simp [assign,q] <;> unfold B <;> linarith only [p.shift]
  have y := c i hi
  rw [← real_score] at y
  exact_mod_cast y


theorem restricted_passes (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Pattern V P r a h g) (f : P ⊆ V.powerset) (l : SimpleLinks V P) :
    Pass V P := by
  let G := r*a-(r-h-1)
  refine ⟨assign g ((a+1)*G) (a*G) a, sum_pos ?_ v, fun i hi => morris_witness p u b f l hi⟩
  intro i _
  have x : 0 < G := p.gpos
  have e : 0 < a := by have := p.amin;omega
  cases y : g i <;> simp [assign,y,e,x]

theorem least_degree (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Pattern V P r a h g) (f : P ⊆ V.powerset) (l : SimpleLinks V P) :
    AtMost V P (a+1) ∧ ¬AtMost V P a := by
  constructor
  · intro i hi
    change deg P i ≤ a+1
    rw [b.degree i hi]
    cases y : g i <;> simp [assign,y]
  intro t
  obtain ⟨w,n,hp⟩ := restricted_passes v p u b f l
  have s := degree_needed f u t (by have := p.big;omega) (q:=fun j => (w j:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (by exact_mod_cast n)
    (fun i hi => by rw [← real_score];exact_mod_cast hp _ hi)
  have e := p.eqn
  have y := p.pos
  omega

end Frankl.SparseFailure
