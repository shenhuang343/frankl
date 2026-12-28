module

public import Frankl.ShiftedCounts
public import Frankl.SlotBound

/-!
# Feasibility of the incidence counts at the integer part of the optimum
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h z : ℕ}

lemma room_integer (q : 0 ≤ room r a h z) :
    (r*a+h)*z+(r+1)*z^2 ≤ a*(a+1) := by
  unfold room at q
  have t : (r*a+h:ℝ)*z+(r+1:ℝ)*z^2 ≤ a*(a+1:ℝ) := by linarith only [q]
  exact_mod_cast t

lemma scale_limit (q : 0 ≤ room r a h z) : r*z ≤ a := by
  by_contra! g
  have t := room_integer q
  have f : 0 < z := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at g;omega)
  nlinarith only [t,Nat.mul_le_mul_left a (show a+1 ≤ r*z by omega),
    Nat.zero_le (h*z),Nat.mul_pos (Nat.succ_pos r) (pow_pos f 2)]

lemma larger (k : 5 ≤ r) (s : h < r) (e : 2^r-1=r*a+h) : r+1 ≤ a := by
  have u : 7 ≤ r ∨ r=5 ∨ r=6 := by omega
  rcases u with g|rfl|rfl
  · have := large_quotient g e s
    omega
  · norm_num at e;omega
  norm_num at e;omega

def Allows (r a h z : ℕ) : Prop :=
  let b := r-h
  let l := (a-h*z)/(h+1)
  let m := (a+1-b*z)/(b+1)
  let x := a+z
  a*(a+1) ≤ (r*a+h)*z+(r+1)*z^2 + (x+1)*(h+1)*l + x*(b+1)*m

lemma almost (s : h*z ≤ a) :
    a ≤ (h+1)*((a-h*z)/(h+1))+h*z+h := by
  have f := Nat.div_add_mod (a-h*z) (h+1)
  have b := Nat.mod_lt (a-h*z) (show 0 < h+1 by omega)
  omega

lemma allows_big (v : r+1 ≤ a) (s : h < r) (p : r*z ≤ a) : Allows r a h z := by
  have l := almost ((Nat.mul_le_mul_right z s.le).trans p)
  have m := almost ((Nat.mul_le_mul_right z (Nat.sub_le r h)).trans (p.trans (Nat.le_succ a)))
  have f : r = h + (r-h) := by omega
  have h' : h ≤ a+z := by omega
  have q : (a+z)*r+h ≤ (a+z)*(a+z+1) := by
    nlinarith only [h',Nat.mul_le_mul_left (a+z) (show r ≤ a+z by omega)]
  unfold Allows
  dsimp
  nlinarith only [Nat.mul_le_mul_left (a+z+1) l,Nat.mul_le_mul_left (a+z) m,q,
    congrArg (fun n => (a+z)*n*(z+1)) f]

theorem allows (k : 3 ≤ r) (s : h < r) (e : 2^r-1=r*a+h)
    (t : 0 ≤ room r a h z) : Allows r a h z := by
  have g := scale_limit t
  rcases (show 5 ≤ r ∨ r=3 ∨ r=4 by omega) with h'|rfl|rfl
  · exact allows_big (larger h' s e) s g
  · norm_num at e
    obtain ⟨rfl,rfl,rfl⟩ : a=2 ∧ h=1 ∧ z=0 := by omega
    unfold Allows;decide
  norm_num at e
  obtain ⟨rfl,rfl,rfl⟩ : a=3 ∧ h=3 ∧ z=0 := by omega
  unfold Allows;decide



lemma proportional (A B C E f : ℚ) (l : 0 ≤ f) (u : f ≤ A*C+B*E) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ A*(t*C)+B*(t*E) = f := by
  rcases eq_or_lt_of_le (l.trans u) with h|h
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    linarith only [u,h,l]
  exact ⟨f/(A*C+B*E),div_nonneg l h.le,(div_le_one h).mpr u,by field_simp⟩

lemma agree (a h b z C E : ℚ)
    (m : ((a+z)+1)*(h+1)*C+(a+z)*(b+1)*E =
      a*(a+1)-(((h+b)*a+h)*z+(h+b+1)*z^2)) :
    let L := b*(a+z+1)
    let H := h*(a+z)
    h*L*(a-h*z-(h+1)*C) = (b+1)*H*(b*(z+E)) ∧
    (h+1)*L*(h*(z+C)) = b*H*(a+1-b*z-(b+1)*E) := by
  dsimp
  constructor <;> linarith only [congrArg (fun x => h*b*x) m]

theorem matching_slots (k : 3 ≤ r) (s : h < r) (e : 2^r-1=r*a+h)
    (t : 0 ≤ room r a h z) :
    let b := r-h
    let A := (a-h*z)/(h+1)
    let B := (a+1-b*z)/(b+1)
    let L := (b:ℚ)*(a+z+1:ℚ)
    let H := (h:ℚ)*(a+z:ℚ)
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      h*L*(a-(h:ℚ)*z-(h+1:ℚ)*(t*A)) = (b+1:ℚ)*H*(b*(z+t*B)) ∧
      (h+1:ℚ)*L*((h:ℚ)*(z+t*A)) = (b:ℚ)*H*(a+1-(b:ℚ)*z-(b+1:ℚ)*(t*B)) := by
  let b := r-h
  let A := (a-h*z)/(h+1)
  let B := (a+1-b*z)/(b+1)
  let F := (a:ℚ)*(a+1:ℚ)-((r*a+h:ℚ)*z+(r+1:ℚ)*(z:ℚ)^2)
  have f : 0 ≤ F := sub_nonneg.mpr (by exact_mod_cast room_integer t)
  have u : F ≤ (a+z+1:ℚ)*(h+1:ℚ)*A + (a+z:ℚ)*(b+1:ℚ)*B := by
    have v := allows k s e t
    unfold F
    rw [sub_le_iff_le_add',← add_assoc]
    exact_mod_cast (show a*(a+1) ≤ (r*a+h)*z+(r+1)*z^2 +
      (a+z+1)*(h+1)*A + (a+z)*(b+1)*B from v)
  obtain ⟨d,m,n,j⟩ := proportional _ _ _ _ _ f u
  have y : (r:ℚ) = (h:ℚ)+b := by exact_mod_cast (show r = h+b by unfold b;omega)
  unfold F at j
  rw [y] at j
  exact ⟨d,m,n,agree a h b z (d*A) (d*B) j⟩



lemma low_slots {c : ℕ} (v : h*z ≤ a) (l : c ≤ (a-h*z)/(h+1)) :
    c + (a-h*z-(h+1)*c) + h*(z+c) = a ∧
    h*(a-h*z-(h+1)*c)+(h+1)*(h*(z+c)) = h*(a+z) := by
  have p := Nat.mul_div_le (a-h*z) (h+1)
  have t := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ l).trans p)
  have u := Nat.sub_add_cancel v
  constructor
  · linarith only [t,u]
  linarith only [congrArg (h*·) t,congrArg (h*·) u]

lemma high_slots {c b : ℕ} (p : 0 < h) (v : b*z ≤ a+1)
    (l : c ≤ (a+1-b*z)/(b+1)) :
    b*(z+c) + (a+1-b*z-(b+1)*c) + c = a+1 ∧
    (h-1)*(b*(z+c))+h*(a+1-b*z-(b+1)*c)+(h+b)*c+(h+b)*z = h*(a+z+1) := by
  have t := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ l).trans
    (Nat.mul_div_le (a+1-b*z) (b+1)))
  have u := Nat.sub_add_cancel v
  constructor
  · linarith only [t,u]
  linarith only [congrArg (h*·) t,congrArg (h*·) u,
    congrArg (·*(b*(z+c))) (Nat.sub_add_cancel p)]


end Frankl.DegreeBound
