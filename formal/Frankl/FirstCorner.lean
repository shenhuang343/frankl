module

public import Frankl.PlateauValues

/-!
# A uniform loss before the first possible limiting density
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {N y b T H L c a x z : ℝ}

lemma corner_zero (h : EitherLine 0 N y (2*(L-2*b+y)))
    (u : 2*b ≤ H+y) (e : L-c ≤ T) (q : 2*c+y ≤ H) :
    3*b-T ≤ H-y ∨ 2*b-T ≤ (H-N/4)/2 := by
  unfold EitherLine at h
  rw [advance,start] at h
  rcases h with h|h
  · left
    linarith only [h,u,e,q]
  right
  linarith only [h,e,q]

lemma early (p : B ⊆ V.powerset) (c : Stable A B) (d : 3*#(cone V B) ≤ 2^#V) :
    3*(#B:ℝ)-surplus V B ≤ #(cone V B)-(#(FullRows.inside V B):ℝ) ∨
    2*(#B:ℝ)-surplus V B ≤ (#(cone V B)-2^#V/4:ℝ)/2 := by
  have h := boundary (dual_closed V c.1) (dual_cube V B)
    (by rwa [ClassAverage.opposite p c.1]) 0
  rw [dual_size p,number_singles p c.1] at h
  exact corner_zero h (both p c.1 d).2 (original_charge p c) (dual_half p c.1)

lemma overlap (p : 0 < N) (d : Pair N H y x z) (g : 3*H ≤ N)
    (q : 3*a ≤ N) (h : 2*a-7/15*N ≤ x) : 3*y ≥ 2*a+H-4/5*N := by
  have e := d.one (d:=(2*a-7/15*N)/N) (by rwa [div_mul_cancel₀ _ p.ne'])
  rw [div_mul_eq_mul_div,div_le_iff₀ p] at e
  have f := mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr q)
  apply le_of_mul_le_mul_right _ p
  linarith only [e,f,mul_nonneg (sub_nonneg.mpr g) p.le]



def Initial (N m L : ℝ) : Prop :=
  L+N/30 < 2/3*N ∨ L+(5/16*N-m) < 2/3*N

lemma combine {u v s : ℝ} (h : 3*y ≥ 2*a+H-4/5*N) (q : 3*a ≤ N) (r : 3*H ≤ N)
    (p : (s+4)*a-2*u < 2/3*N)
    (bnd : 3*b-(2*v-s*b) ≤ H-y ∨ 2*b-(2*v-s*b) ≤ (H-N/4)/2) :
    Initial (2*N) (a+b) ((s+1+4)*(a+b)-2*(u+v+b)) := by
  rcases bnd with e|e
  · left
    linarith only [h,q,r,p,e]
  right
  linarith only [r,p,e]

theorem outset (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset) (s : 6 ≤ #V) :
    Initial (2^#V) #P (((#V:ℝ)+4)*#P-2*AverageGap.mass P) := by
  obtain ⟨i,u,b,_⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u,inter_eq_left.mpr a] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have p : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  have v : 5 ≤ #(V.erase i) := by have := card_erase_add_one u;omega
  obtain ⟨l,h⟩ := four cl r (V.erase i) v
  have j := stable_face cl i (V.erase i)
  have t := across_pair (notMem_erase i V) p g j
  have z := FullRows.bound (closed_part cl _) (downward r inter_subset_left) p (by omega)
  have y : 30*(#A:ℝ) ≤ 7*2^#(V.erase i)+15*#(FullRows.inside (V.erase i) A) :=
    by exact_mod_cast z.main
  have e : 3*(#(cone (V.erase i) B):ℝ) ≤ 2^#(V.erase i) := by exact_mod_cast b.le
  have m := overlap (by positivity) t e l (by linarith only [y])
  have f := early g j b.le
  unfold MinimumShadow.surplus at f
  rw [eq,stack_size (notMem_erase i V) p g,Nat.cast_add,mass_stack (notMem_erase i V) p g,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ']
  exact combine m l e (by linarith only [h]) f


end Frankl.SharpGap
