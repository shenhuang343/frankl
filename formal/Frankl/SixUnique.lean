module

public import Frankl.SixShape

/-!
# An intrinsic description of the minimizers
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Shape (P : CubeFamily α) : Prop := ∃ S X Y : Finset α,
  #S = 5 ∧ X ∪ Y ⊆ S ∧ #X = 3 ∧ #Y = 3 ∧ #(X ∪ Y) = 4 ∧
  P = {S,X ∪ Y,∅,X,Y,S \ (X ∩ Y)}

lemma special_pair (cl : Joined P) (s : #S = 5)
    (h : P = insert S (insert U (insert ∅ H))) (rows : ∀ X ∈ H, #X = 3)
    (x : X ∈ H) (y : Y ∈ H) (n : #(X ∪ Y) = 4) : X ∪ Y = U := by
  have f : H ⊆ P := by
    rw [h]
    exact (subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..))
  have e := cl _ (f x) _ (f y)
  rw [h,mem_insert,mem_insert,mem_insert] at e
  rcases e with z|z|z|z
  · rw [z] at n;omega
  · exact z
  · rw [z,card_empty] at n;omega
  have := rows _ z
  omega

lemma outside_third (cl : Joined P) (r : Reduces P) (m : #P = 6)
    (h : P = {S,X ∪ Y,∅,X,Y,Z}) (n : #(X ∪ Y) = 4) :
    ¬Z ⊆ X ∪ Y := by
  intro e
  have v : P.erase S ⊆ P ∩ (X ∪ Y).powerset := by
    intro W w
    obtain ⟨a,b⟩ := mem_erase.mp w
    refine mem_inter.mpr ⟨b,mem_powerset.mpr ?_⟩
    rw [h] at b
    simp only [mem_insert,mem_singleton] at b
    rcases b with g|g|g|g|g|g
    · exact (a g).elim
    · exact g.subset
    · rw [g];exact empty_subset _
    · rw [g];exact subset_union_left
    · rw [g];exact subset_union_right
    rwa [g]
  have k := (card_le_card v).trans (discrete cl r _).count
  have j : S ∈ P := by rw [h];exact mem_insert_self ..
  rw [n,card_erase_of_mem j,m] at k
  exact (show ¬ 6-1 ≤ (LevelGap.bounds 4).count by decide) k

lemma full_pair (cl : Joined P) (h : P = insert S (insert U (insert ∅ H)))
    (rows : ∀ X ∈ H, #X = 3)
    (x : X ∈ H) (z : Z ∈ H) (out : ¬Z ⊆ U) (a : X ⊆ U) : X ∪ Z = S := by
  have f : H ⊆ P := by
    rw [h]
    exact (subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..))
  have e := cl _ (f x) _ (f z)
  have l : X ⊂ X ∪ Z := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,
    fun u => out ((subset_union_right : Z ⊆ X ∪ Z).trans (u.symm.subset.trans a))⟩
  have t := card_lt_card l
  have v := rows _ x
  rw [h,mem_insert,mem_insert,mem_insert] at e
  rcases e with g|g|g|g
  · exact g
  · exact False.elim (out (subset_union_right.trans g.subset))
  · rw [g,card_empty] at t;omega
  have := rows _ g
  omega

theorem unique_six (cl : Joined P) (r : Reduces P) (m : #P = 6)
    (w : ∑ X ∈ P, #X = 18) : Shape P := by
  obtain ⟨S,s,sub⟩ := top_row cl (by omega)
  obtain ⟨n,U,u,_,k⟩ := wide_row cl r m w s sub
  obtain ⟨H,e,t,b⟩ := remaining_rows r m w s u n k
  have f : H ⊆ P := by
    rw [e]
    exact (subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..))
  obtain ⟨X,x,Y,y,xy,d⟩ := pick_two (f.trans sub) n t b
  have j := special_pair cl n e b x y d
  subst U
  obtain ⟨Z,z,g⟩ := deletion t x y xy
  have h : P = {S,X ∪ Y,∅,X,Y,Z} := by rw [e,g]
  have out := outside_third cl r m h d
  have o := full_pair cl e b x z out subset_union_left
  have q := full_pair cl e b y z out subset_union_right
  have a := mem_powerset.mp (sub u)
  have v : S \ (X ∩ Y) ⊆ Z := by
    intro i hi
    obtain ⟨ii,i0⟩ := mem_sdiff.mp hi
    by_contra iz
    exact i0 (mem_inter.mpr ⟨(mem_union.mp (o.symm ▸ ii)).resolve_right iz,
      (mem_union.mp (q.symm ▸ ii)).resolve_right iz⟩)
  have l := card_sdiff_add_card_eq_card (show X ∩ Y ⊆ S from
    inter_subset_left.trans (mem_powerset.mp (sub (f x))))
  have c := card_union_add_card_inter X Y
  have z0 : S \ (X ∩ Y) = Z := eq_of_subset_of_card_le v (by
    have := b _ x
    have := b _ y
    have := b _ z
    omega)
  exact ⟨S,X,Y,n,a,b _ x,b _ y,d,by rwa [z0]⟩

end Frankl.SharpMean
