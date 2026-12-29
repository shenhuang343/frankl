module

public import Frankl.QuadData

/-!
# From a list certificate to strict failure of Frankl-completeness
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem strict_obstruction [Infinite α] {r : ℕ} {w : α → ℝ}
    (h : V.Nonempty) (p : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (f : ∀ i ∈ V, 0 ≤ w i) (b : ∀ i ∈ V, neighbours P w i < den r * w i) :
    ¬ FC V P := by
  intro a
  obtain ⟨q,v,i⟩ := (iff_certificate p h).mp a
  have g : ∀ j ∈ V, 0 ≤ q j := fun j _ => v.1.1 j
  have d : 0 < ∑ j ∈ V, q j := by rw [show ∑ j ∈ V, q j = 1 from v.2];norm_num
  have e : ∃ j ∈ V, 0 < q j := by
    by_contra! t
    exact d.not_ge (sum_nonpos t)
  obtain ⟨j,hj,x⟩ := e
  have y := sum_le_sum (s:=V) fun k hk => mul_le_mul_of_nonneg_left
    (local_energy p g (necessary_original i) hk u z) (f _ hk)
  rw [symmetric_family p w q] at y
  apply y.not_gt
  refine sum_lt_sum (fun l l' => ?_) ⟨j,hj,?_⟩
  · refine (mul_le_mul_of_nonneg_left (b l l').le (g _ l')).trans_eq ?_
    unfold den
    ring
  refine (mul_lt_mul_of_pos_left (b _ hj) x).trans_eq ?_
  unfold den
  ring

def encode (L : List (List ℕ)) : CubeFamily ℕ := (L.map List.toFinset).toFinset

variable {n : ℕ} {L : List (List ℕ)} {w : ℕ → ℕ}

def Cross (S T : Finset ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∈ T → j ∈ T → False

instance : Std.Symm Cross := ⟨by
  intro S T h i a j b c d e
  exact h i d j e c a b⟩

lemma rows_valid (v : L.all (validList n) = true) :
    ∀ E ∈ L, E.Nodup ∧ #E.toFinset = 4 ∧ E.toFinset ⊆ range n := by
  intro E h
  have y := List.all_eq_true.mp v E h
  simp only [validList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at y
  exact ⟨y.1.1,(List.toFinset_card_of_nodup y.1.1).trans y.1.2,
    fun i hi => mem_range.mpr (y.2 i (List.mem_toFinset.mp hi))⟩

lemma simple_rows (v : L.all (validList n) = true)
    (g : ∀ i < n, (linksAt i L).Nodup) :
    (L.map List.toFinset).Pairwise Cross := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons E L ih =>
    rw [List.map_cons,List.pairwise_cons]
    have d (i : ℕ) (a : i < n) :
        (if i ∈ E then E.erase i ++ linksAt i L else linksAt i L).Nodup := by
      have y := g i a
      by_cases x : i ∈ E <;> simpa [linksAt,List.filter_cons,x] using y
    refine ⟨?_,ih (Bool.and_eq_true_iff.mp v).2 (fun i hi => ?_)⟩
    · intro T h i b j c o a e
      obtain ⟨F,f,rfl⟩ := List.mem_map.mp h
      have y := d i (mem_range.mp ((rows_valid v _ List.mem_cons_self).2.2 b))
      rw [ite_eq_left (List.mem_toFinset.mp b)] at y
      exact (List.nodup_append.mp y).2.2 j ((List.mem_erase_of_ne o.symm).mpr
        (List.mem_toFinset.mp c)) j (List.mem_flatMap.mpr ⟨F,List.mem_filter.mpr
          ⟨f,decide_eq_true (List.mem_toFinset.mp a)⟩,
          (List.mem_erase_of_ne o.symm).mpr (List.mem_toFinset.mp e)⟩) rfl
    have y := d i hi
    split at y
    · exact (List.nodup_append.mp y).2.1
    exact y



lemma encoded_properties (v : L.all (validList n) = true)
    (g : ∀ i < n, (linksAt i L).Nodup) :
    (L.map List.toFinset).Nodup ∧ #(encode L) = L.length ∧
    encode L ⊆ (range n).powerset ∧ Uniform (encode L) 3 ∧ SimpleLinks (range n) (encode L) := by
  have d := simple_rows v g
  have r : ∀ S ∈ L.map List.toFinset, #S = 4 ∧ S ⊆ range n := by
    intro S h
    obtain ⟨E,x,rfl⟩ := List.mem_map.mp h
    exact (rows_valid v E x).2
  have f : (L.map List.toFinset).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    refine List.Pairwise.imp_of_mem (p:=d) ?_
    intro A B a _ z e
    subst B
    have c : #A ≤ 1 := card_le_one.mpr (fun i hi j hj =>
      by_contra fun x => z i hi j hj x hi hj)
    rw [(r A a).1] at c
    omega
  refine ⟨f,(List.toFinset_card_of_nodup f).trans (List.length_map ..),
    fun _ x => mem_powerset.mpr (r _ (List.mem_toFinset.mp x)).2,
    fun _ x => (r _ (List.mem_toFinset.mp x)).1,?_⟩
  intro i _ j hj
  apply card_le_one.mpr
  intro A a B b
  obtain ⟨x,s⟩ := mem_filter.mp a
  obtain ⟨y,t⟩ := mem_filter.mp b
  obtain ⟨X,hx,rfl⟩ := mem_image.mp x
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp y
  obtain ⟨u,iX⟩ := mem_filter.mp hx
  obtain ⟨v',iY⟩ := mem_filter.mp hy
  by_cases o : X = Y
  · rw [o]
  exact (d.forall (List.mem_toFinset.mp u) (List.mem_toFinset.mp v') o i iX j
    (mem_of_mem_erase s) (mem_erase.mp hj).1.symm iY (mem_of_mem_erase t)).elim

lemma link_total (v : L.all (validList n) = true)
    (f : (L.map List.toFinset).Nodup) (i : ℕ) (w : ℕ → ℕ) :
    (∑ X ∈ encode L with i ∈ X, ∑ j ∈ X.erase i, w j) = ((linksAt i L).map w).sum := by
  induction L with
  | nil => simp [linksAt,encode]
  | cons E L ih =>
    have h := List.nodup_cons.mp f
    have d := (rows_valid v _ List.mem_cons_self).1
    have r : E.toFinset.erase i = (E.erase i).toFinset := by
      ext j
      rw [mem_erase,List.mem_toFinset,List.mem_toFinset,d.mem_erase_iff]
    have z : E.toFinset ∉ encode L := fun a => h.1 (List.mem_toFinset.mp a)
    have e : encode (E::L) = insert E.toFinset (encode L) := by simp only [encode,
      List.map_cons,List.toFinset_cons]
    have l := ih (Bool.and_eq_true_iff.mp v).2 h.2
    rw [e,filter_insert]
    by_cases y : i ∈ E
    · rw [ite_eq_left (List.mem_toFinset.mpr y),sum_insert
        (fun a => z (mem_filter.mp a).1),r,List.sum_toFinset w (d.erase i),l]
      simp [linksAt,y]
    rw [ite_eq_right (fun x => y (List.mem_toFinset.mp x)),l]
    simp [linksAt,y]



lemma list_witness (z : 0 < n) (v : L.all (validList n) = true)
    (t : (List.range n).all (testRow L w) = true) :
    L.length*(4:ℝ)/n ∈ nonFCMeans 3 := by
  have g (i : ℕ) (h : i < n) : (linksAt i L).Nodup ∧ 0 < (linksAt i L).length ∧
      0 < w i ∧ ((linksAt i L).map w).sum < 7*w i :=
    of_decide_eq_true (List.all_eq_true.mp t i (List.mem_range.mpr h))
  obtain ⟨f,c,p,u,l⟩ := encoded_properties v fun i h => (g i h).1
  have s : (encode L).biUnion id = range n := by
    refine Subset.antisymm ?_ ?_
    · intro i h
      obtain ⟨X,x,a⟩ := mem_biUnion.mp h
      exact mem_powerset.mp (p x) a
    intro i h
    obtain ⟨j,y⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (g i (mem_range.mp h)).2.1)
    obtain ⟨E,e,_⟩ := List.mem_flatMap.mp y
    obtain ⟨a,b⟩ := List.mem_filter.mp e
    exact mem_biUnion.mpr ⟨E.toFinset,List.mem_toFinset.mpr (List.mem_map.mpr ⟨E,a,rfl⟩),
      List.mem_toFinset.mpr (of_decide_eq_true b)⟩
  have a : (range n).Nonempty := ⟨0,mem_range.mpr z⟩
  refine ⟨ℕ,inferInstance,inferInstance,encode L,?_⟩
  rw [s]
  refine ⟨a,l,u,strict_obstruction (w:=fun i => w i) a p u (by decide)
    (fun i _ => Nat.cast_nonneg _) ?_,?_⟩
  · intro i h
    have b := (g i (mem_range.mp h)).2.2.2
    rw [← link_total v f] at b
    unfold neighbours
    rw [show den 3=7 by norm_num [den]]
    have y := (Nat.cast_lt (α:=ℝ)).mpr b
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using y
  rw [mean,c,s,card_range]
  norm_num

theorem four_lower : (496:ℝ)/219 ∈ nonFCMeans 3 := by
  have a := list_witness (by decide) input124.2 test124
  rw [input124.1] at a
  convert a using 1
  norm_num


end Frankl.FourLevels
