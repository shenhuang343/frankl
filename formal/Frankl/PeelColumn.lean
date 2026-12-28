module

public import Frankl.SmallInternal

/-!
# The two faces at a column with small upper family
-/

@[expose] public section
namespace Frankl.ConeGap
open Finset LocalWeights AverageGap Real CommonBinary UnionImage EdgeStability StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma stable_face (cl : Joined P) (i : α) (V : Finset α) :
    Stable (P ∩ V.powerset) (face₁ i V P) := by
  constructor
  · intro X x Y y
    obtain ⟨a,b⟩ := mem_face₁.mp x
    obtain ⟨c,d⟩ := mem_face₁.mp y
    refine mem_face₁.mpr ⟨union_subset a c,?_⟩
    simpa only [insert_union,union_insert,insert_idem] using cl _ b _ d
  intro X x Y y
  obtain ⟨a,b⟩ := mem_face₁.mp x
  obtain ⟨c,d⟩ := mem_inter.mp y
  refine mem_face₁.mpr ⟨union_subset a (mem_powerset.mp d),?_⟩
  simpa only [insert_union] using cl _ b _ c

lemma stack_identity (P : CubeFamily α) (hi : i ∉ V) :
    P ∩ (insert i V).powerset = stack i (P ∩ V.powerset) (face₁ i V P) := by
  have a : face₀ V (P ∩ (insert i V).powerset) = P ∩ V.powerset := by
    ext X
    simp only [mem_face₀,mem_inter,mem_powerset]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (subset_insert ..)⟩⟩
  have b : face₁ i V (P ∩ (insert i V).powerset) = face₁ i V P := by
    ext X
    simp only [mem_face₁,mem_inter,mem_powerset]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,insert_subset_insert _ h.1⟩⟩
  exact (EdgeStability.split hi inter_subset_right).trans (by rw [a,b])

lemma mass_stack (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    mass (stack i A B) = mass A + mass B + #B := by
  unfold mass stack
  rw [sum_union (independent hi a B),sum_image (lift_inj hi b)]
  have e : ∑ X ∈ B, (#(insert i X):ℝ) = ∑ X ∈ B, ((#X:ℝ)+1) := by
    apply sum_congr rfl
    intro X x
    rw [card_insert_of_notMem (off hi b x),Nat.cast_add,Nat.cast_one]
  rw [e,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_assoc]

lemma cone_upper (P : CubeFamily α) (hi : i ∉ V) :
    #(cone V (face₁ i V P)) ≤
      #(SixTail.upper (P ∩ (insert i V).powerset) (insert i V) i) := by
  have c : cone V (face₁ i V P) ⊆ V.powerset := filter_subset ..
  rw [← card_image_of_injOn (lift_inj hi c)]
  apply card_le_card
  intro X x
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  obtain ⟨s,Z,z,t⟩ := mem_cone.mp y
  obtain ⟨u,v⟩ := mem_face₁.mp z
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_insert i s),insert i Z,
    mem_inter.mpr ⟨v,mem_powerset.mpr (insert_subset_insert i u)⟩,
    mem_insert_self ..,insert_subset_insert i t⟩

theorem pick (r : Reduces P) (s : V.Nonempty) :
    ∃ i ∈ V, 3*#(cone (V.erase i) (face₁ i (V.erase i) P)) < 2^#(V.erase i) := by
  have e := r V s
  unfold Stops at e
  push Not at e
  obtain ⟨i,u,t⟩ := e
  refine ⟨i,u,?_⟩
  have b := cone_upper P (notMem_erase i V)
  rw [insert_erase u] at b
  have c : 2^#V = 2^#(V.erase i)*2 := by rw [← pow_succ,card_erase_add_one u]
  omega



lemma combine_faces (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (h : Stable A B)
    (r : Reduces P) (s : A ⊆ P) (small : 3*#(cone V B) ≤ 2^#V)
    (size : 5 ≤ #A+#B) (ind : 3 ≤ #A → goal #A ≤ mass A) :
    goal (#A+#B) ≤ mass A + mass B + #B := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simpa [mass] using ind (by omega)
  have pos : 0 < #B := by omega
  rcases lt_or_ge #A 3 with t|t
  · have tiny := small_face r s (by omega)
    exact tiny_increment (by exact_mod_cast (show #A ≤ 2 by omega)) (by exact_mod_cast size)
      tiny (one_third b h.1 pos small)
  have y := increment a b h pos small
  have g := ind t
  unfold goal at *
  linarith only [y,g]

theorem internal (cl : Joined P) (r : Reduces P) (V : Finset α)
    (lo : 3 ≤ #(P ∩ V.powerset)) :
    goal #(P ∩ V.powerset) ≤ mass (P ∩ V.powerset) := by
  by_cases hi : #(P ∩ V.powerset) ≤ 4
  · exact base_case (closed_part cl V) r inter_subset_left lo hi
  have s : V.Nonempty := by
    by_contra! t
    have c := card_le_card (inter_subset_right (s₁:=P) (s₂:=V.powerset))
    rw [card_powerset,show #V = 0 by simp [t],pow_zero] at c
    omega
  obtain ⟨i,u,b⟩ := pick r s
  have ih := internal cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [eq,stack_size (notMem_erase i V) a g] at hi ⊢
  rw [mass_stack (notMem_erase i V) a g,Nat.cast_add]
  exact combine_faces a g (stable_face cl i _) r inter_subset_left b.le (by omega) ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u


end Frankl.ConeGap
