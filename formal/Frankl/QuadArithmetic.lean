module

public import Frankl.CoreSelection
public import Frankl.FourSums

/-!
# The 64 integer comparisons for short quadruples
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Kind := Bool × Bool

def toZ (b : Bool) : ℤ := if b then 1 else 0

def level (i : Kind) : ℤ := 45169+17859*toZ i.1+2500*toZ i.2

def demand (s z : ℤ) :=
  (1011425000+114295000*(s-1))*z+7542227011*s-
    (3*48290000+675000*s)*(s-1)+33075994456

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma all_types :
    ∀ i j k : Kind, let a := level i
                     let b := level j
                     let c := level k
                     let d := demand (toZ i.1+toZ j.1+toZ k.1) (toZ i.2+toZ j.2+toZ k.2)
                     14000000*d ≤ 14*(1527*(a+b)+1000*c)^2+3000000*45169^2 ∧
                       3*d ≤ 3*(a^2+b^2+c^2)+14*(a*b+a*c+b*c) := by
  decide +kernel

noncomputable def quad : Plan :=
  ⟨4,2,1,7,45169/2500,63028/2500,0,1,1,3⟩

noncomputable def Plan.need (p : Plan) (s z : ℝ) :=
  p.G (s-1)*z+p.W*s-(3*p.U 0+s*(p.U 1-p.U 0))*(s-1)+p.rate-3*p.unitPay

lemma quad_coefficients :
    quad.G 0=40457/250 ∧ quad.change=22859/1250 ∧
    quad.U 0=4829/625 ∧ quad.U 1=9793/1250 ∧ quad.W=7542227011/6250000 ∧
    quad.unitPay=607287621/3125000 ∧ quad.rate=18359860091/3125000 ∧
    quad.bill=20791297533/6250000 := by
  norm_num [quad,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
    Plan.W,Plan.rate,Plan.unitPay,Plan.C,Plan.bill]

lemma quad_scaled (s z : ℤ) : 6250000*quad.need s z = ↑(demand s z) := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := quad_coefficients
  rw [Plan.need,quad.gamma,a,b,c,d,e,f,g,demand]
  push_cast
  ring



lemma rounded_tag {s z : ℝ} (h : s=0 ∨ s=1) (u : z=0 ∨ z=1) :
    ∃ i : Kind, (toZ i.1:ℝ)=s ∧ (toZ i.2:ℝ)=z ∧
      (level i:ℝ)=2500*(quad.value s+z) := by
  have e (i : Bool) : (toZ i:ℝ)=0 ↔ i=false := by cases i <;> norm_num [toZ]
  have f (s : ℝ) (v : s=0 ∨ s=1) : ∃ i : Bool, (toZ i:ℝ)=s := by
    rcases v with rfl|rfl
    · exact ⟨false,(e _).mpr rfl⟩
    exact ⟨true,by norm_num [toZ]⟩
  obtain ⟨i,rfl⟩ := f s h
  obtain ⟨j,rfl⟩ := f z u
  refine ⟨(i,j),rfl,rfl,?_⟩
  dsimp only [level,Plan.value,quad]
  push_cast
  ring

lemma scaled_short (i j k : Kind) :
    quad.need ((toZ i.1:ℝ)+toZ j.1+toZ k.1) ((toZ i.2:ℝ)+toZ j.2+toZ k.2) ≤
      shortLimit quad.x (level i/2500) (level j/2500) (level k/2500) := by
  let s := toZ i.1+toZ j.1+toZ k.1
  let z := toZ i.2+toZ j.2+toZ k.2
  have l : (14000000:ℝ)*demand s z ≤
      14*(1527*((level i:ℝ)+level j)+1000*level k)^2+3000000*45169^2 := by
    exact_mod_cast (all_types i j k).1
  have h : (3:ℝ)*demand s z ≤ 3*((level i:ℝ)^2+(level j:ℝ)^2+(level k:ℝ)^2)+
      14*((level i:ℝ)*level j+(level i:ℝ)*level k+(level j:ℝ)*level k) := by
    exact_mod_cast (all_types i j k).2
  rw [← quad_scaled] at l h
  dsimp only [s,z] at l h
  push_cast at l h
  rw [shortLimit,show quad.x=45169/2500 by rfl]
  exact le_min (by linarith only [l]) (by linarith only [h])



lemma quad_short {a b d u v w : ℝ} (aa : a=0 ∨ a=1) (bb : b=0 ∨ b=1) (dd : d=0 ∨ d=1)
    (uu : u=0 ∨ u=1) (vv : v=0 ∨ v=1) (ww : w=0 ∨ w=1) :
    quad.need (a+b+d) (u+v+w) ≤
      shortLimit quad.x (quad.value a+u) (quad.value b+v) (quad.value d+w) := by
  obtain ⟨i,g,h,r⟩ := rounded_tag aa uu
  obtain ⟨j,k,l,s⟩ := rounded_tag bb vv
  obtain ⟨t,n,o,m⟩ := rounded_tag dd ww
  have y := scaled_short i j t
  rw [g,h,r,k,l,s,n,o,m] at y
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2500:ℝ) ≠ 0)] using y


end Frankl.FourLevels
