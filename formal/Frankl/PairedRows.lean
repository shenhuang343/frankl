module

public import Frankl.ShortColumns

/-!
# Column signs on two nested faces
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma outer_stable (c : Joined P) (a : A ⊆ P) (v : A ⊆ V.powerset)
    (f : H = P ∩ W.powerset) (Z : Finset α) : Stable A (fibre (P \ H) V Z) := by
  have e {X : Finset α} (x : X ∈ P \ H) {Y : Finset α} (y : Y ∈ P) : X ∪ Y ∈ P \ H := by
    obtain ⟨u,h⟩ := mem_sdiff.mp x
    subst H
    exact mem_sdiff.mpr ⟨c _ u _ y,fun p => h (mem_inter.mpr
      ⟨u,mem_powerset.mpr (subset_union_left.trans (mem_powerset.mp (mem_inter.mp p).2))⟩)⟩
  have r : Joined (P \ H) := fun _ x _ y => e x (mem_sdiff.mp y).1
  refine ⟨(fibre_stable (P:=∅) r (empty_subset _) (empty_subset _)).1,?_⟩
  intro X x Y y
  obtain ⟨T,t,b,rfl⟩ := mem_fibre.mp x
  have s := mem_powerset.mp (v y)
  refine mem_fibre.mpr ⟨_,e t (a y),?_,?_⟩
  · rw [union_sdiff_distrib,b,sdiff_eq_empty_iff_subset.mpr s,union_empty]
  rw [union_inter_distrib_right,inter_eq_left.mpr s]

theorem outer_trace (c : Joined P) (r : Strict P) (a : A ⊆ P) (v : A ⊆ V.powerset)
    (f : H = P ∩ W.powerset) (p : A.Nonempty) :
    2*(∑ X ∈ H, (#(X ∩ V):ℝ)) + ((#P:ℝ)-#H)*(2*lg #A-lg (#P-#H)) ≤ #V*(#P:ℝ) := by
  have s : H ⊆ P := f ▸ inter_subset_left
  let g := fun X : Finset α => 2*(#X:ℝ)-(2*lg #A-lg (#P-#H))
  have y : (#(P \ H):ℝ) = (#P:ℝ)-#H := by
    rw [card_sdiff_of_subset s,Nat.cast_sub (card_le_card s)]
  have l (Z : Finset α) : (#(fibre (P \ H) V Z):ℝ) ≤ (#P:ℝ)-#H := by
    rw [← y]
    exact_mod_cast card_image_le.trans (card_le_card (filter_subset ..))
  have u : 0 ≤ ∑ X ∈ P \ H, g (X ∩ V) := by
    rw [← SingleFace.trace_sum]
    exact sum_nonneg fun Z _ => trace_bound v fibre_internal (outer_stable c a v f Z) p (l Z)
  simp only [g,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,y] at u
  have t := max_trace r V
  rw [← sum_sdiff s] at t
  linarith only [u,t]

lemma trace_difference (v : A = P ∩ V.powerset) (f : H = P ∩ (insert i V).powerset) :
    AverageGap.mass H - ((#H:ℝ)-#A) ≤ ∑ X ∈ H, (#(X ∩ V):ℝ) := by
  have a : A ⊆ H := by
    rw [f,v]
    exact fun _ t => mem_inter.mpr ⟨(mem_inter.mp t).1,
      mem_powerset.mpr ((mem_powerset.mp (mem_inter.mp t).2).trans (subset_insert ..))⟩
  have u (X : Finset α) (x : X ∈ H) :
      (#X:ℝ) ≤ #(X ∩ V) + if X ∈ A then 0 else 1 := by
    by_cases y : X ∈ A
    · have g := mem_powerset.mp (mem_inter.mp (v ▸ y : X ∈ P ∩ V.powerset)).2
      rw [ite_eq_left y,inter_eq_left.mpr g,add_zero]
    rw [ite_eq_right y]
    have g := mem_powerset.mp (mem_inter.mp (f ▸ x : X ∈ P ∩ (insert i V).powerset)).2
    have s : X ⊆ insert i (X ∩ V) := by
      intro j d
      rcases mem_insert.mp (g d) with e|e
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_inter.mpr ⟨d,e⟩))
    exact_mod_cast (card_le_card s).trans (card_insert_le ..)
  have t := sum_le_sum u
  rw [sum_add_distrib] at t
  have h : (∑ X ∈ H, if X ∈ A then (0:ℝ) else 1) = (#H:ℝ)-#A := by
    rw [← sum_sdiff a, sum_eq_zero (s:=A) (fun x b => ite_eq_left b),add_zero]
    have k : (∑ X ∈ H \ A, if X ∈ A then (0:ℝ) else 1) = ∑ _X ∈ H \ A, (1:ℝ) :=
      sum_congr rfl (fun _ b => ite_eq_right (mem_sdiff.mp b).2)
    rw [k,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset a,Nat.cast_sub (card_le_card a)]
  unfold AverageGap.mass
  linarith only [t,h]



noncomputable def expression (x y : ℝ) :=
  3/2*y+2*x+y*lg y-(1-y)*lg (1-y)+2*(1-y)*lg x

variable {m x y : ℝ}

lemma lg_product (v : 0 < x) (w : 0 < y) : lg (x*y) = lg x+lg y := by
  unfold lg
  rw [log_mul v.ne' w.ne',add_div]

lemma paired_real {n : ℕ} (p : 0 < m) (v : 0 < x) (a : 0 < y) (b : y ≤ 1)
    (u : y*m*lg (y*m)+7/2*(y*m)-2*(y*m-x*m)+
      (m-y*m)*(2*lg (x*m)-lg (m-y*m)) < n*m) :
    expression x y < lg (2^n/m) := by
  rw [log_width n p]
  rw [lg_product a p, lg_product v p,show m-y*m = (1-y)*m by ring] at u
  have h : (1-y)*m*lg ((1-y)*m) = (1-y)*m*(lg (1-y)+lg m) := by
    rcases b.eq_or_lt with b|b
    · rw [b,sub_self,zero_mul,zero_mul,zero_mul]
    rw [lg_product (sub_pos.mpr b) p]
  unfold expression
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [h,u]

theorem paired (rule : QuarterMean.Rule α) (c : Joined P) (r : Strict P)
    (v : A = P ∩ V.powerset) (f : H = P ∩ (insert i V).powerset)
    (b : A.Nonempty) (n : 10 ≤ #H) :
    expression (#A/(#P:ℝ)) (#H/(#P:ℝ)) < lg (2^#V/(#P:ℝ)) := by
  have h : H ⊆ P := f ▸ inter_subset_left
  have j : (#H:ℝ) ≤ #P := by exact_mod_cast card_le_card h
  have k : 0 < (#H:ℝ) := by exact_mod_cast (show 0 < #H by omega)
  have a : 0 < (#A:ℝ) := by exact_mod_cast card_pos.mpr b
  have p := k.trans_le j
  have t := outer_trace c r (v ▸ inter_subset_left : A ⊆ P) (v ▸ inter_subset_right) f b
  have q := trace_difference v f
  have z : (#H:ℝ)*lg #H+7/2*#H < 2*AverageGap.mass H := by
    rw [f] at n ⊢
    exact QuarterMean.restricted rule c (fun _ => fails_stop c r) _ n
  refine paired_real p (div_pos a p) (div_pos k p) ((div_le_one p).mpr j) ?_
  rw [div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
  linarith only [z,q,t]


end Frankl.AdjacentGap
