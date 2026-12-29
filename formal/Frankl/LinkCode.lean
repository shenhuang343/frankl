module

public import Frankl.CentralMatching
public import Mathlib.Data.ZMod.Basic

/-!
# Distinct differences and the lift of a bipartite incidence pattern
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {q : Index} (p : Pattern q ι α β) {m : ℕ} [NeZero m]

abbrev Sheet (ι : Type) (m : ℕ) := ZMod m × (ι → ZMod 3)
abbrev Place (α ι : Type) (m : ℕ) := α × Sheet ι m × ℕ

def unitCode (i : ι) (j : ι) : ZMod 3 := if i = j then 1 else 0

omit [Fintype ι] in
lemma unit_inj : Function.Injective (unitCode (ι:=ι)) := by
  intro i j h
  have e := congrFun h j
  by_contra a
  simp [unitCode,a] at e

omit [Fintype ι] in
lemma unit_unique {i j k l : ι} (a : i ≠ j)
    (h : unitCode i - unitCode j = unitCode k - unitCode l) : i = k := by
  have e := congrFun h i
  by_contra b
  have y : (1 : ZMod 3) ≠ -1 := by decide
  by_cases c : l = i
  · simp [unitCode,a.symm,Ne.symm b,c,y] at e
  simp [unitCode,a.symm,Ne.symm b,c] at e

def Pattern.offset (m : ℕ) [NeZero m] (i : ι) : Sheet ι m :=
  (if (p.mark (p.pt i)).1 = (p.kind (p.line i)).1 then 1 else 0,unitCode i)

def Pattern.pin (g : Sheet ι m) (i : ι) : Place α ι m :=
  (p.pt i, g+p.offset m i, 0)

lemma Pattern.offset_inj (m : ℕ) [NeZero m] : Function.Injective (p.offset m) :=
  fun _ _ e => unit_inj (congrArg Prod.snd e)

lemma Pattern.pin_inj (g : Sheet ι m) : Function.Injective (p.pin g) := by
  intro i j e
  have h : g+p.offset m i=g+p.offset m j := congrArg (fun x => x.2.1) e
  exact p.offset_inj m (add_left_cancel h)

lemma Pattern.two {i j k l : ι} {g h : Sheet ι m} (a : i ≠ j)
    (e : p.pin g i=p.pin h k) (f : p.pin g j=p.pin h l) : i = k ∧ g = h := by
  have u : g+p.offset m i=h+p.offset m k := congrArg (fun x => x.2.1) e
  have v : g+p.offset m j=h+p.offset m l := congrArg (fun x => x.2.1) f
  have t := congrArg₂ HSub.hSub u v
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at t
  have y : i = k := unit_unique (k:=k) (l:=l) a (congrArg Prod.snd t)
  exact ⟨y,add_right_cancel (y ▸ u : g+p.offset m k=h+p.offset m k)⟩

def Pattern.stage (p : Pattern q ι α β) (y : β) (g : Sheet ι m) : Finset (Place α ι m) :=
  (univ.filter (fun i => p.line i = y)).image (p.pin g)

lemma Pattern.on_stage (y : β) (g : Sheet ι m) (x : Place α ι m) :
    x ∈ p.stage y g ↔ ∃ i, p.line i = y ∧ p.pin g i = x := by simp [Pattern.stage]

lemma Pattern.stage_profile (y : β) (g : Sheet ι m) :
    Profile (p.stage y g) (fun x => p.mark x.1)
      q.k (q.h+digit (p.kind y).1) (q.h+digit (p.kind y).2) := by
  refine (p.edge y).transfer (p.pin g) (fun i hi => mem_image_of_mem _ hi)
    (fun _ _ _ _ u => p.pin_inj g u) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,hi,rfl⟩

lemma Pattern.unique_stage {x z : Place α ι m} (d : x ≠ z)
    {y y' : β} {g g' : Sheet ι m} (a : x ∈ p.stage y g) (b : z ∈ p.stage y g)
    (c : x ∈ p.stage y' g') (e : z ∈ p.stage y' g') : y=y' ∧ g=g' := by
  obtain ⟨i,hi,rfl⟩ := (p.on_stage ..).mp a
  obtain ⟨j,_,rfl⟩ := (p.on_stage ..).mp b
  obtain ⟨k,hk,f⟩ := (p.on_stage ..).mp c
  obtain ⟨l,_,t⟩ := (p.on_stage ..).mp e
  obtain ⟨rfl,rfl⟩ := p.two (fun h => d (congrArg (p.pin g) h)) f.symm t.symm
  exact ⟨hi.symm.trans hk,rfl⟩

end Frankl.FourLevels
