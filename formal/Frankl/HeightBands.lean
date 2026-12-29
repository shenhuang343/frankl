module

public import Frankl.DropRows

/-!
# Cutting a strict positive vector into finitely many height levels
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : ℝ} {y : α → ℝ} {L p u r : ℕ}

def top (L p u : ℕ) := (p+u)%L = L-1

instance (L p u : ℕ) : Decidable (top L p u) := by unfold top;infer_instance

lemma one_top (L p : ℕ) : #((range L).filter (top L p)) ≤ 1 := by
  apply card_le_one.mpr
  intro u a v b
  obtain ⟨x,m⟩ := mem_filter.mp a
  obtain ⟨z,n⟩ := mem_filter.mp b
  have t : p+u ≡ p+v [MOD L] := Eq.trans m (Eq.symm n)
  exact ((Nat.ModEq.refl p).add_left_cancel t).eq_of_lt_of_lt (mem_range.mp x) (mem_range.mp z)

def removed (P : CubeFamily α) (f : α → ℕ) (L u : ℕ) :=
  P.filter fun X => ∃ i ∈ X, top L (f i) u

omit [DecidableEq α] in
lemma total_removed (f : α → ℕ) (L : ℕ) (w : Uniform P r) :
    ∑ u ∈ range L, #(removed P f L u) ≤ (r+1)* #P := by
  have e (X : Finset α) :
      #((range L).filter fun u => ∃ i ∈ X, top L (f i) u) ≤ #X := by
    let T := fun i => (range L).filter (top L (f i))
    have h : ((range L).filter fun u => ∃ i ∈ X, top L (f i) u) ⊆ X.biUnion T := by
      intro u hu
      obtain ⟨a,i,b,c⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨i,b,mem_filter.mpr ⟨a,c⟩⟩
    exact (card_le_card h).trans (card_biUnion_le.trans
      ((sum_le_sum (s:=X) (fun i _ => one_top L (f i))).trans_eq (by simp)))
  simp only [removed,card_filter]
  rw [sum_comm]
  have b := sum_le_sum (s:=P) (fun X x => (e X).trans_eq (w X x))
  simpa only [card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm (#P)] using b

omit [DecidableEq α] in
lemma pick_shift (f : α → ℕ) (z : 0 < L) (w : Uniform P r) :
    ∃ u < L, L* #(removed P f L u) ≤ (r+1)* #P := by
  obtain ⟨u,x,m⟩ := exists_min_image (range L) (fun u => #(removed P f L u)) ⟨0,mem_range.mpr z⟩
  have e := (sum_le_sum m).trans (total_removed f L w)
  rw [sum_const,nsmul_eq_mul,card_range] at e
  exact ⟨u,mem_range.mp x,e⟩

def groupAt (L u p : ℕ) := (p+u)/L

lemma group_step {j : ℕ} (z : 0 < L) (h : ¬top L p u) (x : j ≤ p+1) :
    groupAt L u j ≤ groupAt L u p := by
  have b : (p+u+1)/L = (p+u)/L := by
    apply Nat.div_eq_of_lt_le
    · exact (Nat.div_mul_le_self _ _).trans (Nat.le_succ _)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ L]
    have a := Nat.mod_lt (p+u) z
    have c := Nat.div_add_mod (p+u) L
    unfold top at h
    omega
  unfold groupAt
  rw [← b]
  exact Nat.div_le_div_right (by omega)



def Heights (V : Finset α) (y : α → ℝ) (D b : ℝ) (f : α → ℕ) :=
  0 < b ∧ ∀ i ∈ V, D^f i ≤ y i / b ∧ y i / b < D^(f i + 1)

omit [DecidableEq α] in
lemma heights (v : V.Nonempty) (h : ∀ i ∈ V, 0 < y i) (d : 1 < D) :
    ∃ b f, Heights V y D b f := by
  obtain ⟨i,a,m⟩ := exists_min_image V y v
  choose! f t using fun j (x : j ∈ V) => exists_nat_pow_near
    ((one_le_div (h i a)).mpr (m j x)) d
  exact ⟨_,f,h i a,t⟩

variable {b : ℝ} {f : α → ℕ}

omit [DecidableEq α] in
lemma Heights.level (h : Heights V y D b f) (d : 1 < D) (x : i ∈ V) (v : j ∈ V)
    (l : y j < D*y i) : f j ≤ f i + 1 := by
  by_contra! t
  have w : D^(f i+1+1) ≤ D^f j := pow_le_pow_right₀ d.le t
  have u := (div_lt_div_of_pos_right l h.1)
  rw [mul_div_assoc] at u
  have c := u.trans (mul_lt_mul_of_pos_left (h.2 i x).2 (by linarith))
  rw [pow_succ'] at w
  exact c.not_ge (w.trans (h.2 j v).1)

noncomputable def factor (L u : ℕ) (D b : ℝ) (k : ℕ) :=
  D^u/(D^(L*k)*b)

omit [DecidableEq α] in
lemma Heights.range (h : Heights V y D b f) (d : 1 < D) (x : i ∈ V) (z : 0 < L) (u : ℕ) :
    1 ≤ factor L u D b (groupAt L u (f i))*y i ∧
    factor L u D b (groupAt L u (f i))*y i ≤ D^L := by
  have p : 0 < D := by linarith
  have a := h.1
  have t : L*groupAt L u (f i) ≤ f i + u ∧ f i+u+1 ≤ L*groupAt L u (f i)+L := by
    unfold groupAt
    have r := Nat.mod_lt (f i+u) z
    have c := Nat.div_add_mod (f i+u) L
    omega
  have q : factor L u D b (groupAt L u (f i))*y i =
      (y i/b*D^u)/D^(L*groupAt L u (f i)) := by
    unfold factor
    field_simp
  rw [q,one_le_div (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · refine (pow_le_pow_right₀ d.le t.1).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (h.2 i x).1 (by positivity)
  rw [mul_comm (D^L),← pow_add]
  refine (mul_le_mul_of_nonneg_right (h.2 i x).2.le (pow_nonneg p.le u)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ d.le
  omega


end Frankl.FiniteThreshold
