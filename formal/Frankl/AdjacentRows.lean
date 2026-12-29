module

public import Frankl.PairCover

/-!
# Small faces and the application to two successive deletions
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x y z a b c m N : ℝ}

lemma short_limit (cl : Joined A) (red : Reduces A) (n : #A ≤ 9) :
    deficit A ≤ 23/5 := by
  unfold deficit SignedGap.gap
  rcases le_or_gt #A 4 with q|q
  · linarith only [CountAll.short cl red q]
  have l : (5:ℝ) ≤ #A := by exact_mod_cast (show 5 ≤ #A from q)
  have u : (#A:ℝ) ≤ 9 := by exact_mod_cast n
  have v := chord_bound (x:=5) (y:=9) (by norm_num) (by norm_num)
    (s:=9-#A) (t:=#A-5) (by linarith) (by linarith) (by linarith) (m:=#A) (by ring)
  have i := mul_le_mul_of_nonneg_left five_bounds.2 (sub_nonneg.mpr u)
  have j := mul_le_mul_of_nonneg_left cost_nine (sub_nonneg.mpr l)
  linarith only [l,u,v,i,j,short_cost cl red n]

lemma fit_six : SignedGap.Fits (2/3) 6 :=
  SignedGap.fits (by norm_num) (by norm_num)
    (power_upper 6 1 13 5 (by norm_num) (by decide) (by decide) (by decide) (by decide))
    (power_upper 3 1 8 5 (by norm_num) (by decide) (by decide) (by decide) (by decide))
    (by norm_num) (by norm_num)

lemma first_limit (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (m : 31 ≤ (#P:ℝ)) (lo : 4*(#P:ℝ) ≤ 2^#W) :
    6*(#(P ∩ W.powerset):ℝ) ≤ 2^#W := by
  by_contra! l
  have g : (9:ℝ) < #(P ∩ W.powerset) := by linarith only [l,m,lo]
  have k : 9 < #(P ∩ W.powerset) := by exact_mod_cast g
  linarith only [lo,l,sparse_at rule cl h k fit_six l.le]

lemma more_nine (p : 31 ≤ m) (lo : 2*m ≤ N) (hi : z ≤ m)
    (f : Change N x y a b) (g : Change (2*N) y z b c)
    (s : 6*y ≤ 2*N) (u : m/3 ≤ c) (small : x ≤ 9 → a ≤ 23/5) :
    9 < x := by
  have w := g.early (by linarith only [lo,hi])
  by_contra! l
  rcases le_total (8*y) (2*N) with v|v
  · rcases le_total y (2/3*m) with t|t
    · linarith only [p,u,w,hi,small l,f.early v,f.small,t]
    have e := g.step .p5 (by linarith only [t,v,hi,p])
    linarith only [p,u,hi,small l,f.early v,f.small,t,e]
  have y₀ := plane1 f s v
  linarith only [p,u,w,hi,small l,y₀,l,g.ordered,lo]

lemma three_big (p : 31 ≤ m) (lo : 2*m ≤ N) (u : N ≤ 4*m) (hi : z ≤ m)
    (g : Change (2*N) y z b c) (q : m/3 ≤ c) (f : b ≤ y/2) (h : c ≤ z/2) :
    2*N ≤ 20*y ∧ 8*z ≤ 2*(2*N) ∧ 2*(2*N) ≤ 24*z := by
  have e : 8*z ≤ 2*(2*N) := by linarith only [lo,hi]
  exact ⟨by linarith only [g.early e,p,u,q,f,hi],e,by linarith only [u,q,h]⟩

lemma internal_limit (rule : QuarterMean.Rule α) (cl : Joined P) (red : Reduces P)
    (e : A = P ∩ V.powerset) (n : 10 ≤ #A) : deficit A ≤ (#A:ℝ)/2 := by
  subst A
  unfold deficit SignedGap.gap
  linarith only [QuarterMean.restricted rule cl red V n]



theorem triple_limit (rule : QuarterMean.Rule α) (cl : Joined P) (r : Strict P)
    (m : 31 ≤ (#P:ℝ)) (lo : 2*(#P:ℝ) ≤ (2:ℝ)^#V) (hi : (2:ℝ)^#V ≤ 4*#P)
    (w : W = insert i V) (u : U = insert j W) (e : (2:ℝ)^#W = 2*2^#V)
    (l : A = P ∩ V.powerset) (f : B = P ∩ W.powerset) (g : C = P ∩ U.powerset)
    (s : Change (2^#V) #A #B (deficit A) (deficit B))
    (t : Change (2*2^#V) #B #C (deficit B) (deficit C)) :
    deficit C < #P/3 := by
  have red : Reduces P := fun _ => fails_stop cl r
  have y₀ : 6*(#B:ℝ) ≤ 2*2^#V := by
    rw [← e,f]
    exact first_limit rule cl r m (by linarith only [e,lo])
  have z₁ : (#C:ℝ) ≤ #P := by
    exact_mod_cast card_le_card (show C ⊆ P from g ▸ inter_subset_left)
  have e₁ : B = P ∩ (insert i V).powerset := by rw [← w,f]
  have e₂ : C = P ∩ (insert j W).powerset := by rw [← u,g]
  by_contra! k
  have small (b : (#A:ℝ) ≤ 9) : deficit A ≤ 23/5 := by
    rw [l] at b ⊢
    exact short_limit (closed_part cl _) (downward red inter_subset_left) (by exact_mod_cast b)
  have x := more_nine m lo z₁ s t y₀ k small
  have a₀ : 9 < #A := by exact_mod_cast x
  have b₀ : 9 < #B := by exact_mod_cast x.trans_le s.ordered
  have c₀ : 9 < #C := by exact_mod_cast (x.trans_le s.ordered).trans_le t.ordered
  have h := internal_limit rule cl red f b₀
  have q := internal_limit rule cl red g c₀
  obtain ⟨y₁,z₀,v⟩ := three_big m lo hi z₁ t k h q
  have ab := card_pos.mp (show 0 < #A by omega)
  have bb := card_pos.mp (show 0 < #B by omega)
  apply k.not_gt
  apply combine (x:=#A) (y:=#B) (z:=#C) (N:=2^#V) (a:=deficit A) (b:=deficit B)
  refine ⟨by linarith only [m],lo,hi,internal_limit rule cl red l a₀,h,s,t,?_,?_,y₀,y₁,z₀,v⟩
  · intro d D y v L line a b
    exact line.counts rule cl r l e₁ ab b₀ a b
  intro d D y v L line a b
  rw [← e] at a b ⊢
  exact line.counts rule cl r f e₂ bb c₀ a b


end Frankl.AdjacentGap
