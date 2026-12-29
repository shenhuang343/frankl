module

public import Frankl.TripleLimit

/-!
# An exact decomposition of the deficit from four times the row count
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def excessRows (P : CubeFamily α) := ∑ X ∈ P, (#X-4)

lemma weight_identity (r : Reduces P) :
    (∑ X ∈ P, #X)+#(triples P)+(if ∅ ∈ P then 4 else 0) = 4*#P+excessRows P := by
  have c (X : Finset α) (x : X ∈ P) :
      #X+(if #X=3 then 1 else 0)+(if X=∅ then 4 else 0) = 4+(#X-4) := by
    rcases eq_empty_or_nonempty X with e|e
    · simp [e]
    rw [ite_eq_right (ne_empty_iff_nonempty.mpr e)]
    have v := ConeGap.three r x e
    split <;> omega
  have t := sum_congr (s₁:=P) rfl c
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
    smul_eq_mul,mul_one,sum_ite_eq',sum_const,smul_eq_mul,mul_comm _ 4] at t
  exact t

theorem slack (r : Reduces P) (s : P ⊆ S.powerset) (e : S ∈ P) (n : 4 ≤ #S) :
    (∑ X ∈ P, #X)+6 = 4*#P+(#S-2-#(triples P))+
      (if ∅ ∈ P then 0 else 4)+excessRows (P.erase S) := by
  have h := weight_identity r
  have k := sparse_triples r s (by omega)
  unfold excessRows at *
  rw [← add_sum_erase _ (fun X : Finset α => #X-4) e] at h
  by_cases z : ∅ ∈ P <;> simp only [z,ite_true,ite_false] at * <;> omega

theorem linear_lower (cl : Joined P) (r : Reduces P) :
    4*#P ≤ (∑ X ∈ P, #X)+6 := by
  by_cases f : #P = 0
  · omega
  obtain ⟨S,y,s⟩ := top_row cl (by omega)
  rcases le_or_gt 4 #S with n|n
  · rw [slack r s y n]
    omega
  have h := weight_identity r
  have u : #(triples P) ≤ 1 := by
    have t : triples P ⊆ {S} := by
      intro X x
      obtain ⟨w,c⟩ := mem_filter.mp x
      exact mem_singleton.mpr (eq_of_subset_of_card_le (mem_powerset.mp (s w)) (by omega))
    simpa only [card_singleton] using card_le_card t
  split at h <;> omega

lemma equality_shape (r : Reduces P) (s : P ⊆ S.powerset) (e : S ∈ P) (n : 4 ≤ #S)
    (w : (∑ X ∈ P, #X)+6 = 4*#P) :
    ∅ ∈ P ∧ #(triples P)+2 = #S ∧ ∀ X ∈ P, X ≠ S → #X ≤ 4 := by
  have u := slack r s e n
  have k := sparse_triples r s (by omega)
  have z : ∅ ∈ P := by by_contra h; rw [ite_eq_right h] at u; omega
  refine ⟨z,by omega,?_⟩
  intro X x d
  have t : X ∈ P.erase S := mem_erase.mpr ⟨d,x⟩
  have v : #X-4 ≤ excessRows (P.erase S) :=
    single_le_sum (f:=fun Y : Finset α => #Y-4) (fun _ _ => Nat.zero_le _) t
  omega


lemma triples_three (r : Reduces P) (x : X ∈ triples P) (y : Y ∈ triples P)
    (z : Z ∈ triples P) (a : X ≠ Y) (b : X ≠ Z) (c : Y ≠ Z) :
    5 ≤ #((X ∪ Y) ∪ (X ∪ Z)) := by
  let K : CubeFamily α := {X,Y,Z}
  have d : K ⊆ triples P := by
    intro T t
    simp only [K,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl <;> assumption
  have f : K ⊆ ((X ∪ Y) ∪ (X ∪ Z)).powerset := by
    intro T t
    simp only [K,mem_insert,mem_singleton] at t
    refine mem_powerset.mpr ?_
    rcases t with rfl|rfl|rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    exact subset_union_right.trans subset_union_right
  have h : 2 ≤ #((X ∪ Y) ∪ (X ∪ Z)) := by
    have t := card_le_card (show X ⊆ (X ∪ Y) ∪ (X ∪ Z) from subset_union_left.trans subset_union_left)
    have v := (mem_filter.mp x).2
    omega
  have t := sparse_triples (downward r (d.trans (filter_subset ..))) f h
  have v : triples K = K := filter_eq_self.mpr fun T e => (mem_filter.mp (d e)).2
  have k : #K = 3 := by simp [K,a,b,c]
  rw [v,k] at t
  omega

lemma one_top (s : P ⊆ S.powerset) (n : 6 ≤ #S) (x : X ∈ triples P)
    (y : Y ∈ triples P) (z : Z ∈ triples P) (c : Y ≠ Z)
    (a : X ∪ Y = S) (b : X ∪ Z = S) : False := by
  have g {U : Finset α} (u : U ∈ triples P) (d : X ∪ U = S) : S \ X = U := by
    have e := card_sdiff_add_card_eq_card (mem_powerset.mp (s (mem_filter.mp x).1))
    refine eq_of_subset_of_card_le ?_ (by
      have := (mem_filter.mp x).2
      have := (mem_filter.mp u).2
      omega)
    intro i t
    obtain ⟨h,k⟩ := mem_sdiff.mp t
    rw [← d] at h
    exact (mem_union.mp h).resolve_left k
  exact c ((g y a).symm.trans (g z b))

lemma one_proper (cl : Joined P) (r : Reduces P) (n : 6 ≤ #S)
    (small : ∀ T ∈ P, T ≠ S → #T ≤ 4)
    (x : X ∈ triples P) (y : Y ∈ triples P) (z : Z ∈ triples P)
    (a : X ≠ Y) (b : X ≠ Z) (c : Y ≠ Z)
    (u : X ∪ Y ≠ S) (v : X ∪ Z ≠ S) : False := by
  have e := triples_three r x y z a b c
  obtain ⟨x0,x1⟩ := mem_filter.mp x
  have f := cl _ x0 _ (mem_filter.mp y).1
  have g := cl _ x0 _ (mem_filter.mp z).1
  have i := card_le_card (show X ⊆ (X ∪ Y) ∩ (X ∪ Z) from
    subset_inter subset_union_left subset_union_left)
  have j := card_union_add_card_inter (X ∪ Y) (X ∪ Z)
  have := small _ f u
  have := small _ g v
  have k := small _ (cl _ f _ g) (by intro h;rw [h] at j;omega)
  omega

theorem at_most_two (cl : Joined P) (r : Reduces P) (s : P ⊆ S.powerset)
    (n : 6 ≤ #S) (small : ∀ T ∈ P, T ≠ S → #T ≤ 4) : #(triples P) ≤ 2 := by
  by_contra! h
  obtain ⟨X,x,Y,y,Z,z,a,b,c⟩ := two_lt_card.mp h
  by_cases u : X ∪ Y = S
  · have j : X ∪ Z ≠ S := one_top s n x y z c u
    have k : Y ∪ Z ≠ S := one_top s n y x z b ((union_comm _ _).trans u)
    exact one_proper cl r n small z x y b.symm c.symm a
      (by rwa [union_comm]) (by rwa [union_comm])
  have j : X ∪ Z = S := Classical.byContradiction fun w => one_proper cl r n small x y z a b c u w
  have k : Y ∪ Z = S := Classical.byContradiction fun w => one_proper cl r n small y x z a.symm c b
    (by rwa [union_comm]) w
  exact one_top s n z x y a ((union_comm _ _).trans j) ((union_comm _ _).trans k)

theorem five_only (cl : Joined P) (r : Reduces P) (s : P ⊆ S.powerset) (e : S ∈ P)
    (m : 5 ≤ #P) (w : (∑ X ∈ P, #X)+6 = 4*#P) :
    #S = 5 ∧ ∅ ∈ P ∧ #(triples P)=3 ∧ #P ≤ 9 := by
  obtain ⟨Z,z,u⟩ := CountAll.top_size cl r m
  have b := card_le_card (mem_powerset.mp (s z))
  obtain ⟨p,k,t⟩ := equality_shape r s e (by omega) w
  have n : #S=5 := by
    by_contra g
    have := at_most_two cl r s (by omega) t
    omega
  have d := (discrete cl r S).count
  rw [inter_eq_left.mpr s,n] at d
  exact ⟨n,p,by omega,d.trans (by decide)⟩


theorem next_integer (cl : Joined P) (r : Reduces P) (m : 10 ≤ #P) :
    4*#P ≤ (∑ X ∈ P, #X)+5 := by
  by_contra! h
  have b := linear_lower cl r
  obtain ⟨S,e,s⟩ := top_row cl (by omega)
  obtain ⟨_,_,_,d⟩ := five_only cl r s e (by omega) (by omega)
  omega

theorem exact_short (cl : Joined P) (r : Reduces P) (s : P ⊆ S.powerset) (e : S ∈ P)
    (m : 5 ≤ #P) :
    (∑ X ∈ P, #X)+6 = 4*#P ↔ #S=5 ∧ ∅ ∈ P ∧ #(triples P)=3 := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨a,b,c,_⟩ := five_only cl r s e m a
    exact ⟨a,b,c⟩
  rintro ⟨n,v,t⟩
  have z : excessRows (P.erase S) = 0 := by
    refine sum_eq_zero fun X h => ?_
    have u := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp (s (mem_of_mem_erase h)),ne_of_mem_erase h⟩)
    omega
  rw [slack r s e (by omega),n,t,ite_eq_left v,z]
  omega

end Frankl.QuarterMean
