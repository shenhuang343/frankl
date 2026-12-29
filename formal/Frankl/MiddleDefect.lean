module

public import Frankl.DefectLines

/-!
# A nearby lower face at the second contact
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ} {m w b T : ℝ}

lemma inequalities (z : Zone (2^n) m ((n:ℝ)*m-2*w))
    (lo : 57/10*m ≤ 2^n) (hi : 2^n ≤ 13/2*m) :
    (32/5*m-2^n ≤ 5000*defect m w) ∧
    (reserve n m w ≤ 3*defect m w) ∧
    (2^n ≤ 32/5*m → reserve n m w ≤ defect m w) := by
  rcases le_total (2^n) (32/5*m) with t|t
  · have f := below (w:=w) lo t
    have v : 0 < reserve n m w := sub_pos.mpr z.middle
    refine ⟨?_,?_,fun _ => ?_⟩ <;> linarith only [t,f,v]
  have f := beyond (w:=w) t hi
  have v : 23/640*(2^n-32/5*m) < reserve n m w := by
    unfold reserve
    linarith only [z.last]
  refine ⟨?_,?_,fun p => ?_⟩
  · linarith only [t,v,f]
  · linarith only [t,v,f]
  linarith only [p,v,f]

lemma middle (s : SplitZone (2^n) m ((n:ℝ)*m-2*w) b T)
    (lo : 57/10*m ≤ 2^n) (hi : 2^n ≤ 13/2*m)
    (sub : (n:ℝ)*m-2*w+12/5*m <
      5/24*2^n+1/5*(m-b)+7/5*b-T) :
    m/5800 ≤ defect m w ∨ Near (2^n/2) m (m-b) w := by
  obtain ⟨x,r,t⟩ := inequalities s.toZone lo hi
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  rcases s.either with h|h
  · right
    have l : b/5+(2^n-32/5*m)/32 < reserve n m w := by
      unfold reserve
      linarith only [sub,h]
    have d : 0 < reserve n m w := sub_pos.mpr s.middle
    rw [near_iff]
    constructor <;> linarith only [r,d,l,x]
  left
  have v : 2^n/12000 < reserve n m w := by
    unfold reserve
    linarith only [h]
  rcases le_total (2^n) (32/5*m) with e|e
  · linarith only [t e,lo,v,p]
  linarith only [r,e,v,p]



lemma split (rule : Data α) (cl : Joined P) (r : Reduces P)
    (m : P ⊆ V.powerset) (k : 7 ≤ #V) (t : 10 ≤ #P)
    (lo : 57/10*(#P:ℝ) ≤ 2^#V) (hi : (2:ℝ)^#V ≤ 13/2*#P) :
    Concentrated P V := by
  obtain ⟨i,u,f,j⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  let T := MinimumShadow.surplus (V.erase i) B
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have p : B ⊆ (V.erase i).powerset := filter_subset ..
  have e := notMem_erase i V
  have h := exterior rule a p (stable_face cl _ _) f.le j e
  have v : 6 ≤ #(V.erase i) := by have := card_erase_add_one u;omega
  have q := through_one rule (closed_part cl (V.erase i)) (downward r inter_subset_left) a v h
  have eq : P = stack i A B := by
    have s := stack_identity P e
    rwa [insert_erase u,inter_eq_left.mpr m] at s
  have cnt : (#P:ℝ) = #A+(#B:ℝ) := by rw [eq,stack_size e a p,Nat.cast_add]
  have w : AverageGap.mass P = AverageGap.mass A+AverageGap.mass B+#B := by
    rw [eq,mass_stack e a p]
  have z : SplitZone (2^#V) #P ((#V:ℝ)*#P-2*AverageGap.mass P) #B T := by
    unfold T MinimumShadow.surplus
    unfold MinimumShadow.surplus at q
    rw [cnt,w,← card_erase_add_one u,Nat.cast_succ,pow_succ']
    convert q using 1
    ring
  have support := DenseLimit.support rule.dense.first cl r (V.erase i) v
  have price : (#V:ℝ)*#P-2*AverageGap.mass P+12/5*#P <
      5/24*2^#V+1/5*((#P:ℝ)-#B)+7/5*#B-T := by
    unfold T MinimumShadow.surplus
    rw [cnt,w,← card_erase_add_one u,Nat.cast_succ,pow_succ']
    change (#(V.erase i):ℝ)*#A-2*AverageGap.mass A+16/5*#A < _ at support
    linarith only [support]
  rcases middle z lo hi price with g|g
  · refine ⟨∅,empty_subset _,?_⟩
    rw [card_empty,pow_zero]
    exact no_cost (by exact_mod_cast t) g (by positivity)
  refine ⟨V.erase i,erase_subset _ _,?_⟩
  rw [show (#P:ℝ)-#B=(#A:ℝ) by linarith only [cnt],
    show (2:ℝ)^#V/2=2^#(V.erase i) by rw [← card_erase_add_one u,pow_succ];ring] at g
  exact g


end Frankl.MeanStability
