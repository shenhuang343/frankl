module

public import Frankl.BlockLine17
public import Frankl.BlockLine40
public import Frankl.BlockLine60

/-!
# Three support lines from successive minimum shadows
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Zone (M m E : ℝ) : Prop where
  first : E+13/5*m < 103/375*M
  middle : E+12/5*m < 23/96*M
  last : E+217/100*m < 391/1920*M

structure SplitZone (M m E b T : ℝ) : Prop extends Zone M m E where
  either : 7/5*b-T ≤ 0 ∨ E+12/5*m < 479/2000*M

lemma together {N p R x h y a z b T d G : ℝ}
    (u : Origin N p R x) (s : Chain N x h y a z b T d G) :
    SplitZone (2*(2*N)) (p+d+b) ((R+p-d-G)+(p+d)-b-T) b T := by
  have l := batch60 u s
  have q := batch40 u s
  have r := batch17 u s
  unfold Line at l q r
  constructor
  · constructor <;> linarith only [l,q,r]
  rcases switch40 u s with t|t
  · exact Or.inl t
  unfold Line at t
  exact Or.inr (by linarith only [t])

theorem through_one (rule : Data α) (cl : Joined P) (r : Reduces P)
    (m : P ⊆ V.powerset) (k : 6 ≤ #V) {b T : ℝ}
    (h : Outside (2^#V) #(FullRows.inside V P) #(small V P 2) b T) :
    SplitZone (2*2^#V) (#P+b) ((#V:ℝ)*#P-2*AverageGap.mass P+#P-b-T) b T := by
  obtain ⟨i,u,f,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u,inter_eq_left.mpr m] at eq
  let C := P ∩ (V.erase i).powerset
  let D := face₁ i (V.erase i) P
  have a : C ⊆ (V.erase i).powerset := inter_subset_right
  have p : D ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have e := notMem_erase i V
  have q := across_pair e a p j
  have l := second e a p
  rw [insert_erase u,← eq] at q l
  have lc : (#(FullRows.inside (V.erase i) C):ℝ)+#(FullRows.inside (V.erase i) D) ≤
      #(small V P 2) := by exact_mod_cast l
  have s := origin (closed_part cl (V.erase i)) (downward r inter_subset_left) a
    (by have := card_erase_add_one u;omega)
  have y : (#(FullRows.inside (V.erase i) D):ℝ) ≤ #(cone (V.erase i) D) := by
    exact_mod_cast card_le_card (show FullRows.inside (V.erase i) D ⊆ cone (V.erase i) D from
      fun X x => mem_cone.mpr ⟨(FullRows.mem_inside.mp x).1,X,FullRows.sub x,Subset.rfl⟩)
  rw [← card_erase_add_one u,pow_succ'] at h
  have corr := interior rule a p j f.le t e
  have w := together s ⟨by positivity,Nat.cast_nonneg _,q,lc,y,by exact_mod_cast f.le,corr,h⟩
  unfold MinimumShadow.surplus at w
  rw [eq,stack_size e a p,Nat.cast_add,mass_stack e a p,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ']
  convert w using 1
  ring

theorem three_lines (rule : Data α) (cl : Joined P) (r : Reduces P)
    (m : P ⊆ V.powerset) (k : 7 ≤ #V) :
    Zone (2^#V) #P ((#V:ℝ)*#P-2*AverageGap.mass P) := by
  obtain ⟨i,u,f,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u,inter_eq_left.mpr m] at eq
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have p : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have e := notMem_erase i V
  have h := exterior rule a p j f.le t e
  have w := through_one rule (closed_part cl (V.erase i)) (downward r inter_subset_left)
    a (by have := card_erase_add_one u;omega) h
  unfold MinimumShadow.surplus at w
  rw [eq,stack_size e a p,Nat.cast_add,mass_stack e a p,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ']
  convert w.toZone using 1
  ring


end Frankl.SmallBlocks
