module

public import Frankl.CutTables

/-!
# Upper-face bounds from four mixtures of truncations
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {N h b o T : ℝ}

structure Upper (N b T : ℝ) : Prop where
  two : 2*b-T ≤ 5/36*N
  one : b-T ≤ 23/500*N
  zero : -T ≤ 1/80*N
  neg : -b-T ≤ 1/192*N

lemma below_sixth (f : Facts N h b o T) (s : 6*h ≤ N) : Upper N b T := by
  have x := f.six s
  have a := f.line 2
  have y := f.line 3
  have z := f.line 4
  have u := f.line 5
  norm_num at a y z u
  constructor <;> linarith only [s,f.pos,x,a,y,z,u]

lemma above_sixth {z γ : ℝ} (q : Priced C T γ) (r : Rates z γ) :
    Upper (z*#(domain C)) #C T := by
  constructor
  · linarith only [(two_valid q r).bound (two_checks r)]
  · linarith only [(one_valid q r).bound (one_checks r)]
  · linarith only [(zero_valid q r).bound (zero_checks r)]
  · linarith only [(negative_valid q r).bound (negative_checks r)]

theorem upper (p : B ⊆ V.powerset) (h : Stable A B) (d : Controls V A B)
    (s : 3*#(cone V B) ≤ 2^#V) :
    Upper (2^#V) #B (surplus V B) := by
  rcases le_total (6*#(cone V B)) (2^#V) with l|l
  · exact below_sixth (budget p h d s) (by exact_mod_cast l)
  obtain ⟨z,γ,r,e,q⟩ := parameters p h d l s
  have a := above_sixth q r
  rwa [e,dual_size p] at a

structure Table (N n m w : ℝ) : Prop where
  card : 3*m ≤ N
  four : (n+4)*m-2*w ≤ 2*N/3
  three : (n+3)*m-2*w ≤ 29*N/72
  two : (n+2)*m-2*w ≤ 4039*N/18000
  one : (n+1)*m-2*w ≤ 533*N/4500
  zero : n*m-2*w ≤ 8903*N/144000

lemma Table.extend {n a x y : ℝ} (s : Table N n a x)
    (f : Facts N h b o (2*y-n*b)) (t : b ≤ h) (g : Upper N b (2*y-n*b)) :
    Table (N*2) (n+1) (a+b) (x+y+b) := by
  constructor
  · linarith only [s.card,f.small,t]
  · linarith only [s.card,s.four,f.three]
  · linarith only [s.four,g.two]
  · linarith only [s.three,g.one]
  · linarith only [s.two,g.zero]
  · linarith only [s.one,g.neg]

theorem table (cl : Joined P) (r : Reduces P) (e : ∅ ∉ P) (V : Finset α) :
    Table (2^#V) #V #(P ∩ V.powerset) (AverageGap.mass (P ∩ V.powerset)) := by
  by_cases s : V.Nonempty
  · obtain ⟨i,u,b,t⟩ := minimum r s
    have ih := table cl r e (V.erase i)
    have eq := stack_identity P (notMem_erase i V)
    rw [insert_erase u] at eq
    have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
    have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
    have m : face₁ i (V.erase i) P ⊆ cone (V.erase i) (face₁ i (V.erase i) P) :=
      fun X x => mem_cone.mpr ⟨mem_powerset.mp (g x),X,x,Subset.rfl⟩
    rw [eq,stack_size (notMem_erase i V) a g,mass_stack (notMem_erase i V) a g,
      ← card_erase_add_one u,pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_add]
    exact ih.extend (budget g (stable_face cl i _) t b.le) (by exact_mod_cast card_le_card m)
      (upper g (stable_face cl i _) t b.le)
  have k : P ∩ V.powerset = ∅ := by
    rw [not_nonempty_iff_eq_empty.mp s]
    ext X
    simp only [mem_inter,mem_powerset,subset_empty,notMem_empty,iff_false]
    rintro ⟨p,rfl⟩
    exact e p
  rw [k,not_nonempty_iff_eq_empty.mp s]
  constructor <;> norm_num [AverageGap.mass]
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.Truncation
