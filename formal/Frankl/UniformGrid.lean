module

public import Frankl.MarginGrid
public import Frankl.FinitePrices

/-!
# Uniform convergence without an a log a exponent or a spread term
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M a : ℕ} {q x : ℝ}

lemma relative_upper (h : 2 ≤ r) (u : Common q r) (z : 0 < a)
    (g : den r * relativeFactor a q (den r) ≤ M) (e : x ∈ nonFCMeans r) :
    x ≤ gridMean r M+((r:ℝ)+1)/((a:ℝ)+1) := by
  obtain ⟨α,_,_,P,n,l,v,d,rfl⟩ := e
  let V := P.biUnion id
  have p : P ⊆ V.powerset := fun X x =>
    mem_powerset.mpr fun i e => mem_biUnion.mpr ⟨X,x,e⟩
  obtain ⟨F,f,y,w⟩ := independent_margin p v h n l d u z
  have t := relative_positive h u a
  obtain ⟨b,k⟩ := read_margin (f.trans p) (fun X x => v X (f x)) t w
  have m := b.margin_grid h t g k
  have j : (#F:ℝ)*((r:ℝ)+1)/#V ∈ gridValues r M :=
    Or.inr ⟨Inc V F,↥V,↥F,↥V,inferInstance,inferInstance,inferInstance,inferInstance,
      n.to_subtype,inferInstance,inferInstance,inferInstance,inferInstance,b.reduced,m,
      by rw [Fintype.card_coe,Fintype.card_coe]⟩
  have b' : (#F:ℝ)*((r:ℝ)+1)/#V ≤ gridMean r M :=
    le_csSup ⟨threshold r,fun _ y => local_upper h (grid_subset r M y)⟩ j
  have e' : ((a:ℝ)+1)*((#P:ℝ)-#F) ≤ (#V:ℝ) := by
    have m' := (Nat.cast_le (α:=ℝ)).mpr y
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (card_le_card f)] at m'
    exact m'
  have n' : (0:ℝ) < #V := by exact_mod_cast card_pos.mpr n
  have a' : (0:ℝ) < a+1 := by positivity
  exact nice_mean n' a' (by positivity) e' b'

theorem uniform_grid (h : 2 ≤ r) (u : Common q r) (z : 0 < a)
    (g : den r * ((2*(a:ℝ)+1)*max ((3*q*(den r)^2)^a) ((den r)^(4*a+2))) ≤ M) :
    gridMean r M ≤ threshold r ∧ threshold r ≤ gridMean r M+((r:ℝ)+1)/((a:ℝ)+1) :=
  ⟨csSup_le ⟨0,Or.inl rfl⟩ (fun _ x => local_upper h (grid_subset _ _ x)),
    csSup_le ⟨_,one_edge h⟩ (fun _ e => relative_upper h u z g e)⟩

theorem finite_interval (h : 2 ≤ r) (u : Common q r) (z : 0 < a)
    (g : den r * ((2*(a:ℝ)+1)*max ((3*q*(den r)^2)^a) ((den r)^(4*a+2))) ≤ M) :
    ∃ L : ℝ, IsLeast {v | ∃ p : Fin M → ℝ, GridLP r p v} L ∧
      L ≤ threshold r ∧ threshold r ≤ L+((r:ℝ)+1)/((a:ℝ)+1) := by
  have a' := relative_positive h u a
  have b := den_pos (show 0 < r by omega)
  have m : (0:ℝ) < M := (mul_pos b a').trans_le g
  exact ⟨_,finite_program h (by exact_mod_cast m),uniform_grid h u z g⟩

end Frankl.FiniteThreshold
