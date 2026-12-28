module

public import Frankl.LaterTrace

/-!
# Counting additions at one exterior base and selecting pair generators
-/
@[expose] public section
namespace Frankl.TraceAccounting
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature TraceReduction LaterTrace

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}


def bit (H : Finset (Finset α)) (U : Finset α) : ℤ := if U ∈ H then 1 else 0

lemma binary (H : Finset (Finset α)) (U : Finset α) :
    0 ≤ bit H U ∧ bit H U ≤ 1 := by unfold bit; split <;> omega

lemma bit_one : bit H U = 1 ↔ U ∈ H := by simp [bit]

lemma bit_zero : bit H U = 0 ↔ U ∉ H := by simp [bit]

def seven (U : Finset α) (a b c : α) :=
  ({U, insert a U, insert b U, insert c U, insert a (insert b U),
    insert a (insert c U), insert b (insert c U)} : Finset (Finset α))

lemma cover (place : Place G {a,b,c} U) :
    TwoMarks.extra G U ⊆ seven U a b c := by
  intro X hx
  obtain ⟨e,no⟩ := place.loc X hx
  have u : U ⊆ X := by rw [← e]; exact sdiff_subset
  have parts (z) (h : z ∈ X) : z ∈ U ∨ z = a ∨ z = b ∨ z = c := by
    by_cases k : z ∈ ({a,b,c} : Finset α)
    · exact .inr (by simpa only [mem_insert,mem_singleton] using k)
    exact .inl (e ▸ mem_sdiff.mpr ⟨h,k⟩)
  simp only [seven,mem_insert,mem_singleton]
  have all : ¬(a ∈ X ∧ b ∈ X ∧ c ∈ X) :=
    fun h => no (insert_subset h.1 (insert_subset h.2.1 (singleton_subset_iff.mpr h.2.2)))
  by_cases f : a ∈ X <;> by_cases g : b ∈ X <;> by_cases h : c ∈ X
  · exact False.elim (all ⟨f,g,h⟩)
  · right; right; right; right; left; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    simp only [mem_insert]; grind only
  · right; right; right; right; right; left; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    simp only [mem_insert]; grind only
  · right; left; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    simp only [mem_insert]; grind only
  · right; right; right; right; right; right; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    simp only [mem_insert]; grind only
  · right; right; left; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    simp only [mem_insert]; grind only
  · right; right; right; left; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    simp only [mem_insert]; grind only
  · left; ext z; have := parts z; have o : z ∈ U → z ∈ X := fun p => u p
    grind only

theorem tally (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dis : Disjoint U ({a,b,c} : Finset α)) (sub : H ⊆ seven U a b c)
    (f : Finset α → ℤ) :
    ∑ X ∈ H, f X = bit H U * f U + bit H (insert a U) * f (insert a U) +
     bit H (insert b U) * f (insert b U) + bit H (insert c U) * f (insert c U) +
     bit H (insert a (insert b U)) * f (insert a (insert b U)) +
     bit H (insert a (insert c U)) * f (insert a (insert c U)) +
     bit H (insert b (insert c U)) * f (insert b (insert c U)) := by
  have au : a ∉ U := fun h => disjoint_left.mp dis h (by simp)
  have bu : b ∉ U := fun h => disjoint_left.mp dis h (by simp)
  have cu : c ∉ U := fun h => disjoint_left.mp dis h (by simp)
  have e : ∑ X ∈ H, f X = ∑ X ∈ seven U a b c, bit H X * f X := by
    rw [← sum_subset sub (f := fun X => bit H X * f X)
      (fun X _ hx => by simp [bit,hx])]
    exact sum_congr rfl (fun X hx => by simp [bit,hx])
  rw [e]
  have neq (X Y : Finset α) (n : (a ∈ X ↔ a ∈ Y) → (b ∈ X ↔ b ∈ Y) →
      (c ∈ X ↔ c ∈ Y) → False) : X ≠ Y := by rintro rfl; simp at n
  unfold seven
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton]
  · ring
  all_goals
    simp only [mem_insert,mem_singleton,not_or]
    repeat' constructor
    all_goals
      apply neq
      simp [au,bu,cu,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]


structure Chart (G : Finset (Finset α)) (U : Finset α) (a b c : α)
    (x y z p q r : ℤ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  place : Place G {a,b,c} U
  xa : bit (TwoMarks.extra G U) (insert a U) = x
  yb : bit (TwoMarks.extra G U) (insert b U) = y
  zc : bit (TwoMarks.extra G U) (insert c U) = z
  pab : bit (TwoMarks.extra G U) (insert a (insert b U)) = p
  qac : bit (TwoMarks.extra G U) (insert a (insert c U)) = q
  rbc : bit (TwoMarks.extra G U) (insert b (insert c U)) = r

variable {u v w p q r : ℤ}
variable (d : Chart G U a b c u v w p q r)
include d

lemma swap_first : Chart G U b a c v u w p r q := by
  refine ⟨d.ab.symm,d.bc,d.ac,?_,d.yb,d.xa,d.zc,?_,d.rbc,d.qac⟩
  · rw [insert_comm]
    exact d.place
  rw [insert_comm]
  exact d.pab

lemma swap_last : Chart G U a c b u w v q p r := by
  refine ⟨d.ac,d.ab,d.bc.symm,?_,d.xa,d.zc,d.yb,d.qac,d.pab,?_⟩
  · rw [pair_comm c b]
    exact d.place
  rw [insert_comm]
  exact d.rbc

theorem counts :
    let E := TwoMarks.extra G U
    (#E : ℤ) = 1 + u + v + w + p + q + r ∧
    (degree E a : ℤ) = u + p + q ∧
    (degree E b : ℤ) = v + p + r ∧
    (degree E c : ℤ) = w + q + r := by
  have au : a ∉ U := fun h => disjoint_left.mp d.place.dis h (by simp)
  have bu : b ∉ U := fun h => disjoint_left.mp d.place.dis h (by simp)
  have cu : c ∉ U := fun h => disjoint_left.mp d.place.dis h (by simp)
  have count := tally d.ab d.ac d.bc d.place.dis (cover d.place)
  have one := count (fun _ => 1)
  have ca := count (fun X => if a ∈ X then 1 else 0)
  have cb := count (fun X => if b ∈ X then 1 else 0)
  have cc := count (fun X => if c ∈ X then 1 else 0)
  simp [sum_boole,au,bu,cu,d.ab,d.ac,d.bc,d.ab.symm,d.ac.symm,d.bc.symm,
    d.xa,d.yb,d.zc,d.pab,d.qac,d.rbc,bit_one.mpr d.place.fresh] at one ca cb cc
  exact ⟨one,ca,cb,cc⟩

lemma ranges : (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧ (0 ≤ w ∧ w ≤ 1) ∧
    (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) ∧ (0 ≤ r ∧ r ≤ 1) := by
  rw [← d.xa,← d.yb,← d.zc,← d.pab,← d.qac,← d.rbc]
  exact ⟨binary ..,binary ..,binary ..,binary ..,binary ..,binary ..⟩

theorem big (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G)
    (cap : ∀ t, 0 ≤ gap G t)
    (out : ∀ t, t ∉ ({a,b,c} : Finset α) → 8 ≤ gap G t)
    (aa : u = 1) (bb : v = 1) (cc : w = 0) (pp : p = 1) (qq : q = 1) :
    Result G 7 := by
  let H := fill G U
  let E := TwoMarks.extra G U
  let n := #E
  have rng := ranges d
  obtain ⟨ne,ea,eb,ec⟩ := counts d
  have cs : #E + #G = #H := (gain G U).1
  have n1 : (n : ℤ) = 5 + r := by unfold n E; omega
  have a1 := (mem_sdiff.mp (bit_one.mp (d.xa.trans aa))).1
  have b1 := (mem_sdiff.mp (bit_one.mp (d.yb.trans bb))).1
  have ac := (mem_sdiff.mp (bit_one.mp (d.qac.trans qq))).1
  have no : insert c U ∉ H := by
    intro h
    have old : insert c U ∈ G := by_contra fun bad =>
      bit_zero.mp (d.zc.trans cc) (mem_sdiff.mpr ⟨h,bad⟩)
    have o := (mem_sdiff.mp (bit_one.mp (d.qac.trans qq))).2
    obtain ⟨Y,gy,e⟩ := mem_image.mp ((mem_union.mp a1).resolve_left
      (mem_sdiff.mp (bit_one.mp (d.xa.trans aa))).2)
    have eq : insert c U ∪ Y = insert a (insert c U) := by
      rw [insert_union,e,insert_comm]
    exact o (eq ▸ hc _ old _ gy)
  have cl := TwoMarks.closed hc U
  have abc : insert a (insert b (insert c U)) ∈ H := by
    have e : insert a (insert c U) ∪ insert b U = insert a (insert b (insert c U)) := by
      rw [insert_union,insert_union,union_insert,union_self,insert_comm c b]
    exact e ▸ cl _ ac _ b1
  have l : n = 5 ∨ n = 6 := by omega
  have eq : #H = #G + n := by unfold n; omega
  refine second cl (TwoMarks.sub G U ep) d.place.upper (mem_sdiff.mp d.place.fresh).1
    d.place.dis no ac abc d.bc ?_ size eq l ?_ ?_ ?_ ?_
  · intro z
    exact (mem_sdiff.mp (bit_one.mp (d.rbc.trans (by omega)))).1
  · rw [filled]
    have := cap a
    dsimp [n,E,gap] at *
    omega
  · rw [filled]
    have := cap b
    dsimp [n,E,gap] at *
    omega
  · rw [filled]
    have := cap c
    dsimp [n,E,gap] at *
    omega
  intro t xa xb xc
  have := out t (by simp [xa,xb,xc])
  exact le_trans (sub_le_sub_right this _) (loss ..)



omit d
def Pair (G : Finset (Finset α)) (a b c : α) : Prop :=
  ∃ X, Generator G X ∧ a ∈ X ∧ b ∈ X ∧ c ∉ X

lemma flip (g : Pair G a b c) : Pair G b a c := by
  obtain ⟨X,t,m,n,o⟩ := g
  exact ⟨X,t,n,m,o⟩

include d
theorem gen_pair (hc : Joined G) (pp : p = 1) (miss : v = 0) :
    Pair G a b c ∧ Pair (fill G U) a b c := by
  have pb := bit_one.mp (d.pab.trans pp)
  obtain ⟨m,o⟩ := mem_sdiff.mp pb
  obtain ⟨Y,gy,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left o)
  have du (x) (h : x ∈ ({a,b,c} : Finset α)) : x ∉ U :=
    fun z => disjoint_left.mp d.place.dis z h
  have bu := du b (by simp)
  have cu := du c (by simp)
  have by' : b ∈ Y := (mem_union.mp (e.symm ▸
    (mem_insert_of_mem (mem_insert_self b U) : b ∈ insert a (insert b U)) :
      b ∈ U ∪ Y)).resolve_left bu
  have no : insert b U ∉ fill G U := by
    intro g
    have old : insert b U ∈ G := by_contra fun t =>
      bit_zero.mp (d.yb.trans miss) (mem_sdiff.mpr ⟨g,t⟩)
    have eq : insert b U ∪ Y = insert a (insert b U) := by
      rw [insert_union,e,insert_comm,insert_idem]
    exact o (eq ▸ hc _ old _ gy)
  obtain ⟨X,gen,bx,xy⟩ := witness gy by'
  have sub : U ∪ X ⊆ insert a (insert b U) := e ▸ union_subset_union (Subset.refl U) xy
  have cu' : c ∉ X := by
    intro k
    have := sub (mem_union_right U k)
    simp [d.ac.symm,d.bc.symm,cu] at this
  have ax : a ∈ X := by
    by_contra h
    have eq : U ∪ X = insert b U := by
      apply Subset.antisymm
      · intro x hx
        rcases mem_insert.mp (sub hx) with r|r
        · subst x
          exact False.elim (h ((mem_union.mp hx).resolve_left (du a (by simp))))
        exact r
      exact insert_subset (mem_union_right _ bx) subset_union_left
    exact no (mem_union_right _ (mem_image.mpr ⟨_,gen.1,eq⟩))
  have small : ¬ U ⊆ X := by
    intro incl
    have eq : X = insert a (insert b U) := Subset.antisymm (subset_union_right.trans sub)
      (insert_subset ax (insert_subset bx incl))
    exact o (eq ▸ gen.1)
  have old (A) (h : A ∈ fill G U) (s : A ⊆ X) : A ∈ G := by
    by_contra n
    have t := (d.place.loc A (mem_sdiff.mpr ⟨h,n⟩)).1
    exact small (by rw [← t]; exact sdiff_subset.trans s)
  refine ⟨⟨X,gen,ax,bx,cu'⟩,X,⟨TwoMarks.sub _ _ gen.1,gen.2.1,?_⟩,ax,bx,cu'⟩
  intro A ha B hb eq
  exact gen.2.2 _ (old A ha (eq ▸ subset_union_left)) _ (old B hb (eq ▸ subset_union_right)) eq

theorem pair_if (hc : Joined G) (pp : p = 1) (miss : u = 0 ∨ v = 0) :
    Pair G a b c ∧ Pair (fill G U) a b c := by
  rcases miss with t|t
  · exact (gen_pair (swap_first d) hc pp t).imp flip flip
  exact gen_pair d hc pp t

end Frankl.TraceAccounting
