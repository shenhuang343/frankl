module

public import Frankl.TableMean

/-!
# Extracting finite slot data from a restricted witness
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Inc (V : Finset α) (P : CubeFamily α) :=
  {j : ↥P × ↥V // j.2.val ∈ j.1.val}

def original (x : Inc V P) : α := x.val.2.val

def parts (V : Finset α) (X : ↥P) (S : Finset α) : Finset (Inc V P) :=
  univ.filter fun j => j.val.1 = X ∧ original j ∈ S

def placed (c : Finset α → Finset α) (V : Finset α) (P : CubeFamily α) :
    Finset (Inc V P) := univ.filter fun j => original j ∈ c j.val.1.val

lemma parts_iff {x : ↥P} {j : Inc V P} : j ∈ parts V x S ↔ j.val.1=x ∧ original j ∈ S := by
  simp [parts]

lemma parts_inj (V : Finset α) (x : ↥P) (S : Finset α) :
    Set.InjOn original (↑(parts V x S) : Set (Inc V P)) := by
  intro i a j b h
  exact Subtype.ext (Prod.ext ((parts_iff.mp a).1.trans (parts_iff.mp b).1.symm) (Subtype.ext h))

lemma parts_image {x : ↥P} (p : P ⊆ V.powerset) (s : S ⊆ x.val) :
    (parts V x S).image original = S := by
  ext j
  constructor
  · intro h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact (parts_iff.mp a).2
  intro g
  have m := s g
  let i : Inc V P := ⟨(x,⟨j,mem_powerset.mp (p x.property) m⟩),m⟩
  exact mem_image.mpr ⟨i,parts_iff.mpr ⟨rfl,g⟩,rfl⟩

lemma full_parts {r : ℕ} (p : P ⊆ V.powerset) (u : Uniform P r) (x : ↥P) :
    #(univ.filter fun j : Inc V P => j.val.1=x)=r+1 := by
  have m : (univ.filter fun j : Inc V P => j.val.1=x) = parts V x x.val := by
    ext i
    rw [parts_iff,mem_filter]
    exact ⟨fun a => ⟨a.2,a.2 ▸ i.property⟩,fun a => ⟨mem_univ _,a.1⟩⟩
  rw [m,← card_image_of_injOn (parts_inj V x x.val),parts_image p Subset.rfl,u _ x.property]

variable {c : Finset α → Finset α} {W : Finset α → α → Finset α}

def ask (c : Finset α → Finset α) (W : Finset α → α → Finset α) (X : Finset α) (i : α) :=
  if i ∈ c X then W X i else c X

def askAt (c : Finset α → Finset α) (W : Finset α → α → Finset α) (i : Inc V P) :=
  parts V i.val.1 (ask c W i.val.1.val (original i))

lemma asks (h : ValidSets P c W) (x : X ∈ P) (i : α) :
    (ask c W X i).Nonempty ∧ ask c W X i ⊆ (c X).erase i := by
  by_cases u : i ∈ c X
  · rw [ask,ite_eq_left u]
    exact ((h X x).2.2 i u).symm
  rw [ask,ite_eq_right u,erase_eq_of_notMem u]
  exact ⟨card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h X x).2.1),Subset.rfl⟩



lemma asks_into (h : ValidSets P c W) (i : Inc V P) :
    ask c W i.val.1.val (original i) ⊆ i.val.1.val :=
  (asks h i.val.1.property (original i)).2.trans
    ((erase_subset ..).trans (h _ i.val.1.property).1)

lemma ask_valid (p : P ⊆ V.powerset) (h : ValidSets P c W) (i : Inc V P) :
    (askAt c W i).Nonempty ∧ askAt c W i ⊆ placed c V P ∧
      ∀ j ∈ askAt c W i, j.val.1=i.val.1 ∧ j ≠ i := by
  obtain ⟨x,a⟩ := asks h i.val.1.property (original i)
  refine ⟨?_,?_,?_⟩
  · have u : ((askAt c W i).image original).Nonempty := by
      rw [askAt,parts_image p (asks_into h i)]
      exact x
    exact image_nonempty.mp u
  · intro j b
    obtain ⟨u,z⟩ := parts_iff.mp b
    exact mem_filter.mpr ⟨mem_univ _,by rw [u];exact mem_of_mem_erase (a z)⟩
  intro j b
  obtain ⟨u,z⟩ := parts_iff.mp b
  exact ⟨u,fun e => (mem_erase.mp (a z)).1 (congrArg original e)⟩

lemma spend_eq (p : P ⊆ V.powerset) (h : ValidSets P c W) (y : α → ℝ) (x : ↥V) :
    (∑ i ∈ placed c V P with i.val.2=x,
      FactorCosts.price (fun j => y (original j)) (askAt c W i)) = spend P c W y x.val := by
  refine sum_bij (fun i _ => i.val.1.val) ?_ ?_ ?_ ?_
  · intro i m
    obtain ⟨v,e⟩ := mem_filter.mp m
    have a : original i ∈ c i.val.1.val := (mem_filter.mp v).2
    exact mem_filter.mpr ⟨i.val.1.property,by rw [← e];exact a⟩
  · intro i m j n e
    exact Subtype.ext (Prod.ext (Subtype.ext e)
      ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm))
  · intro X k
    obtain ⟨u,m⟩ := mem_filter.mp k
    let i : Inc V P := ⟨(⟨X,u⟩,x),(h X u).1 m⟩
    exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩,rfl⟩
  intro i m
  obtain ⟨v,e⟩ := mem_filter.mp m
  have a : original i ∈ c i.val.1.val := (mem_filter.mp v).2
  have y' := copy_price (y:=fun j => y (original j)) (z:=y)
    (parts_inj V i.val.1 (ask c W i.val.1.val (original i))) (fun _ _ => rfl)
  rw [parts_image p (asks_into h i),ask,ite_eq_left a] at y'
  rw [← e,askAt,ask,ite_eq_left a]
  exact y'.symm

theorem read_table {r : ℕ} {B : ℝ} (p : P ⊆ V.powerset) (u : Uniform P r)
    (h : RestrictedWitness V P B) :
    ∃ d : Table r (Inc V P) (↥V) (↥P), ∀ x, ∃ w : ℕ, d.w x=w ∧ (w:ℝ) ≤ B := by
  obtain ⟨c,W,v,w,b⟩ := h
  let d : Table r (Inc V P) (↥V) (↥P) :=
    { pt := fun j => j.val.2
      line := fun j => j.val.1
      live := placed c V P
      w := fun x => w x.val
      pos := fun x => by exact_mod_cast (b _ x.property).1
      menu := askAt c W
      size := full_parts p u
      choice := ask_valid p v
      cheap := fun x => (spend_eq p v (fun j => w j) x).trans_lt (b _ x.property).2.2 }
  exact ⟨d,fun x => ⟨w x.val,rfl,(b _ x.property).2.1⟩⟩


end Frankl.FiniteThreshold
