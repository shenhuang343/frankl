module

public import Frankl.PairCasesMid

/-!
# A common vector for all five ranges
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma close_case (w : Many V A) (op : p ∉ V) (oq : q ∉ V)
    (b : Capped V A (41/256)) : Produced V A p q := by
  let f := assignWith p q V A close
  have e (i) (hi : i ∈ V) : f i = close (missed V A i) (missingLow V A i) :=
    value op oq hi _
  have c : Capped V A (95/512) := fun i hi => le_trans (b i hi) (by norm_num)
  have r : Large V A f := ⟨w,c,fun i hi => by rw [e i hi];exact le_max_left ..⟩
  have g (i) (hi : i ∈ V) : 169 ≤ f i := by
    rw [e i hi]
    exact le_max_of_le_right (le_max_left ..)
  have j (i) (hi : i ∈ V) : 180-69*missed V A i ≤ f i := by
    rw [e i hi]
    exact le_max_of_le_right (le_max_right ..)
  refine ⟨f,⟨w.fit,r.min,?_,?_,?_⟩,by simp [f,assignWith],by simp [f,assignWith]⟩
  · intro i hi
    rw [e i hi]
    exact close_max (missed_pos ..)
  · intro D a d
    exact r.all_principal j a d
  intro i hi D a d
  rw [e i hi]
  exact r.close_accept b g hi a d

theorem selection (op : p ∉ V) (oq : q ∉ V) (a : A ⊆ V.powerset)
    (n : 433*2^#V ≤ 512*#A) :
    ∃ f, Recipe V A f ∧ f p = 270 ∧ f q = 270 := by
  have w : Many V A := by
    refine ⟨a,?_⟩
    rw [QuarterFC.level,le_div_iff₀ (by positivity)]
    have v : 433*(2:ℝ)^#V ≤ 512*#A := by exact_mod_cast n
    linarith only [v]
  by_cases g : Capped V A (41/256)
  · exact close_case w op oq g
  by_cases v : Capped V A (95/512)
  · exact wide_case w op oq v g
  by_cases k : Capped V A (2/9)
  · exact moderate_case w op oq k v
  by_cases r : Capped V A (23/100)
  · exact flat_case w op oq r k
  exact raw_case w op oq r

end Frankl.PairClosure
