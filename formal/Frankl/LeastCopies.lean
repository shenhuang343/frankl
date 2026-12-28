module

public import Frankl.SmallWitness

/-!
# The least numbers of copies for fixed tests
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : α → CubeFamily α} {a b c m : α → ℕ}

noncomputable def debt (V : Finset α) (A : CubeFamily α) (T : α → CubeFamily α)
    (c : α → ℕ) (j : α) : ℝ :=
  mark j A + ∑ i ∈ V, (c i:ℝ)*mark j (T i)

def Ends (V : Finset α) (A : CubeFamily α) (T : α → CubeFamily α) (c : α → ℕ) :=
  ∀ j ∈ V, debt V A T c j < 0

def below (V : Finset α) (a b : α → ℕ) := ∀ i ∈ V, a i ≤ b i

def addOne (a : α → ℕ) (i : α) (j : α) := a j + if j=i then 1 else 0

inductive Reach (V : Finset α) (A : CubeFamily α) (T : α → CubeFamily α) :
    (α → ℕ) → Prop where
  | base : Reach V A T 0
  | step {a : α → ℕ} {i : α} : Reach V A T a → i ∈ V → 0 ≤ debt V A T a i →
      Reach V A T (addOne a i)

lemma debt_comparison (t : ∀ i ∈ V, Simple V P i (T i))
    (h : below V a b) (u : i ∈ V) (e : a i = b i) :
    debt V A T a i ≤ debt V A T b i := by
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  by_cases g : i = j
  · subst j
    rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j hj) ((t j hj).others u g)

theorem reachable_le (t : ∀ i ∈ V, Simple V P i (T i)) (w : Ends V A T b)
    (h : Reach V A T a) : below V a b := by
  induction h with
  | base => exact fun _ _ => Nat.zero_le _
  | @step a i _ u p ih =>
    intro j hj
    by_cases g : j = i
    · subst j
      have d : a i ≠ b i := fun e => (w i u).not_ge (p.trans (debt_comparison t ih u e))
      simp only [addOne,ite_true]
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (ih i u) d)
    simpa [addOne,g] using ih j hj


lemma step_size (u : i ∈ V) (a : α → ℕ) :
    ∑ j ∈ V, addOne a i j = (∑ j ∈ V, a j) + 1 := by
  simp [addOne,sum_add_distrib,u]

theorem terminates (t : ∀ i ∈ V, Simple V P i (T i)) (w : Ends V A T b) :
    ∃ c, Reach V A T c ∧ Ends V A T c := by
  suffices g : ∀ k : ℕ, ∀ a, Reach V A T a → (∑ i ∈ V, b i) ≤ (∑ i ∈ V, a i)+k →
      ∃ c, Reach V A T c ∧ Ends V A T c from
    g (∑ i ∈ V, b i) 0 .base (by simp)
  intro k
  induction k with
  | zero =>
    intro a h e
    refine ⟨a,h,fun i u => ?_⟩
    by_contra! p
    have r := reachable_le t w (Reach.step h u p)
    have v := sum_le_sum (s:=V) r
    rw [step_size u] at v
    omega
  | succ k ih =>
    intro a h e
    by_cases l : Ends V A T a
    · exact ⟨a,h,l⟩
    unfold Ends at l
    push Not at l
    obtain ⟨i,u,p⟩ := l
    exact ih _ (Reach.step h u p) (by rw [step_size u];omega)

theorem same_counts (t : ∀ i ∈ V, Simple V P i (T i))
    (h : Reach V A T a) (k : Reach V A T b) (f : Ends V A T a) (g : Ends V A T b) :
    ∀ i ∈ V, a i = b i :=
  fun i u => le_antisymm (reachable_le t g h i u) (reachable_le t f k i u)

theorem least_counts (p : P ⊆ V.powerset) (v : V.Nonempty) (f : ¬Certificate V P) :
    ∃ (T : α → CubeFamily α) (c : α → ℕ), (∀ i ∈ V, Simple V P i (T i)) ∧
      Reach V (start V P) T c ∧ Ends V (start V P) T c ∧
      (∀ i ∈ V, c i ≤ 2^((#V-1)^2)) ∧
      ∀ b, Ends V (start V P) T b → below V c b := by
  obtain ⟨T,a,t,k,y⟩ := negative_counts p v f
  have w : Ends V (start V P) T a := y
  obtain ⟨c,h,e⟩ := terminates t w
  exact ⟨T,c,t,h,e,fun i u => (reachable_le t w h i u).trans (k i u),
    fun _ g => reachable_le t g h⟩

end Frankl.SmallExtension
