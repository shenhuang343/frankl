module

public import Frankl.InternalBalance

/-!
# Unavoidable pairs and independent singleton columns in the internal family
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The two columns agree on all rows internal to the marked cube. -/
def Twins (V : Finset α) (H : CubeFamily α) (i j : α) :=
  ({i,j} : Finset α) ∈ H ∧ ∀ X ∈ H, X ⊆ V → (i ∈ X ↔ j ∈ X)

theorem twins (p : P ⊆ V.powerset) (k : Hits V P) (n : 2 ≤ #V)
    (s : P ⊆ H) (c : Joined H) (e : ∅ ∈ H) (r : AtMostHalf V H) (hi : i ∈ V)
    (a : {i} ∉ H) : ∃ j ∈ V.erase i, Twins V H i j := by
  obtain g|⟨j,hj,w⟩ := column_choice p k n s c e r hi
  · exact (a (mem_inter.mp g).1).elim
  have b := (mem_inter.mp w.1).1
  refine ⟨j,hj,b,?_⟩
  have v := mem_of_mem_erase hj
  obtain g|⟨l,hl,d⟩ := column_choice p k n s c e r v
  · have t := erase_singleton c (mem_inter.mp g).1 b (r _ v)
    rw [pair_comm,erase_insert (show j ∉ ({i} : Finset α) from fun g =>
      (mem_erase.mp hj).1 (mem_singleton.mp g))] at t
    exact (a t).elim
  have u := d.2 _ w.1 (mem_insert_of_mem (mem_singleton_self j))
  rcases mem_insert.mp u with z|z
  · subst l
    intro X x y
    have f := mem_inter.mpr ⟨x,mem_powerset.mpr y⟩
    exact ⟨w.2 _ f,d.2 _ f⟩
  exact ((mem_erase.mp hl).1 (mem_singleton.mp z)).elim

lemma independent (c : Joined H) (r : AtMostHalf V H) (a : ∀ i ∈ V, {i} ∈ H)
    (x : X ∈ H) (y : Y ⊆ V) : X \ Y ∈ H ∧ X ∪ Y ∈ H := by
  induction Y using Finset.induction_on with
  | empty => simpa using x
  | @insert i U hi ih =>
    obtain ⟨u,v⟩ := insert_subset_iff.mp y
    obtain ⟨b,d⟩ := ih v
    have g := erase_singleton c (a _ u) b (r _ u)
    have t := add_singleton c (a _ u) d
    rw [show X \ insert i U = (X \ U).erase i by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto,union_insert]
    exact ⟨g,t⟩


lemma pair_limit (p : P ⊆ V.powerset) (s : P ⊆ H)
    (hi : i ∈ V) (hj : j ∈ V.erase i) (w : Twins V H i j)
    {l b : α} (u : l ∈ (V.erase i).erase j)
    (v : b ∈ V.erase l) (d : Twins V H l b) :
    4*(#(col P i):ℝ) ≤ faceSize V := by
  let U := ((V.erase i).erase j).erase l
  have t : #(col P i) ≤ #U.powerset := by
    refine card_le_card_of_injOn (fun X => X ∩ U)
      (fun X _ => mem_powerset.mpr inter_subset_right) ?_
    intro X x Y y eq
    change X ∩ U = Y ∩ U at eq
    obtain ⟨m,n⟩ := mem_filter.mp x
    obtain ⟨r,f⟩ := mem_filter.mp y
    have g := mem_powerset.mp (p m)
    have h := mem_powerset.mp (p r)
    have a (k) (z : k ≠ l) : k ∈ X ↔ k ∈ Y := by
      by_cases o : k = i
      · subst k
        exact iff_of_true n f
      by_cases e : k = j
      · subst k
        exact iff_of_true ((w.2 X (s m) g).mp n) ((w.2 Y (s r) h).mp f)
      by_cases x₀ : k ∈ V
      · have t : k ∈ U := mem_erase.mpr ⟨z,mem_erase.mpr ⟨e,mem_erase.mpr ⟨o,x₀⟩⟩⟩
        have a : k ∈ X ∩ U ↔ k ∈ Y ∩ U := by rw [eq]
        simpa only [mem_inter,t,and_true] using a
      exact iff_of_false (fun t => x₀ (g t)) (fun t => x₀ (h t))
    ext k
    by_cases z : k = l
    · subst k
      exact (d.2 X (s m) g).trans ((a b (mem_erase.mp v).1).trans (d.2 Y (s r) h).symm)
    exact a _ z
  rw [card_powerset] at t
  have card : #(V.erase i) = #U+2 := by
    have h₁ := card_erase_add_one hj
    have h₂ := card_erase_add_one u
    unfold U
    omega
  rw [size_erase hi,card,pow_add]
  have b₁ : (#(col P i):ℝ) ≤ 2^#U := by exact_mod_cast t
  linarith only [b₁]

theorem others_free (p : P ⊆ V.powerset) (k : Hits V P) (n : 2 ≤ #V)
    (s : P ⊆ H) (c : Joined H) (e : ∅ ∈ H) (r : AtMostHalf V H)
    (hi : i ∈ V) (hj : j ∈ V.erase i) (w : Twins V H i j) :
    ∀ l ∈ (V.erase i).erase j, ({l} : Finset α) ∈ H := by
  intro l hl
  by_contra t
  obtain ⟨b,v,d⟩ := twins p k n s c e r (mem_of_mem_erase (mem_of_mem_erase hl)) t
  have x := pair_limit p s hi hj w hl v d
  linarith only [x,size_pos V,k.one _ hi]

end Frankl.EqualFaces
