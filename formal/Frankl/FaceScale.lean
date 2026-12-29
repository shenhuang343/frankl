module

public import Frankl.ThreeFaces

/-!
# Selecting the three faces at a dyadic scale
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


omit [DecidableEq α] in
lemma dyadic_scale (p : 0 < #P) :
    ∃ k : ℕ, 7/4*(#P:ℝ) ≤ 2^k ∧ (2:ℝ)^k ≤ 7/2*#P := by
  let j := Nat.log 2 (7*#P)
  have u : 2^j ≤ 7*#P := Nat.pow_log_le_self _ (by omega)
  have v : 7*#P < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have nz : 0 < j := by
    by_contra! l
    rw [show j=0 by omega,pow_one] at v
    omega
  rw [pow_succ] at v
  have d : 2^j=2^(j-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel nz]
  rw [d] at u v
  have h : 7*(#P:ℝ) ≤ 2^(j-1)*2*2 := by exact_mod_cast v.le
  have g : (2:ℝ)^(j-1)*2 ≤ 7*#P := by exact_mod_cast u
  exact ⟨j-1,by linarith only [h],by linarith only [g]⟩

theorem model (rule : SmallBlocks.Data α) (cl : Joined P) (st : Strict P) (m : 5 ≤ #P) :
    ∃ N x y z a b c : ℝ, Frame #P N x y z a b c (deficit P) := by
  have big := start rule.sparse cl st m
  obtain ⟨k,lo,hi⟩ := dyadic_scale (P:=P) (by omega)
  have red : Reduces P := fun _ => fails_stop cl st
  obtain ⟨S,_,p⟩ := top_row cl (by omega)
  have width₀ := width (k:=k) rule.sparse.earlier cl st p m
    (by linarith only [hi,show 0 ≤ (#P:ℝ) by positivity])
  obtain ⟨U,_,card,chain⟩ := WeightedGap.descend cl red p width₀
  obtain ⟨W,j,u,d,t⟩ := column_step (V:=U) rule.sparse cl st (by omega)
  obtain ⟨V,i,w,n,s⟩ := column_step (V:=W) rule.sparse cl st (by omega)
  have e : #V=k := by omega
  have h : #W=k+1 := by omega
  rw [e] at s
  rw [h,pow_succ'] at t
  exact ⟨_,_,_,_,_,_,_,
    assemble rule cl st (by exact_mod_cast big) lo hi w u e h rfl rfl rfl s t chain⟩


end Frankl.WeightedGap
