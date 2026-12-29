module

public import Frankl.LinkCode

/-!
# The lifted linear system retains all point and edge requirements
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {q : Index} (p : Pattern q ι α β) {m : ℕ} [NeZero m]
  {y y' : β} {g g' : Sheet ι m}

lemma Pattern.stage_inj (a : Good q) (h : p.stage y g = p.stage y' g') :
    y=y' ∧ g=g' := by
  have l : 1 < #(p.stage y g) := by
    have t : (1:ℝ) < #(p.stage y g) := by rw [(p.stage_profile y g).size];linarith only [a.k]
    exact_mod_cast t
  obtain ⟨x,hx,z,hz,b⟩ := one_lt_card.mp l
  exact p.unique_stage b hx hz (h ▸ hx) (h ▸ hz)

noncomputable def Pattern.label (X : Finset (Place α ι m)) : Cell := by
  classical
  exact if h : ∃ y, ∃ g : Sheet ι m, p.stage y g = X then
    p.kind (Classical.choose h) else (false,false)

lemma Pattern.label_eq (a : Good q) (y : β) (g : Sheet ι m) :
    p.label (p.stage y g) = p.kind y := by
  unfold Pattern.label
  have h : ∃ v, ∃ w : Sheet ι m, p.stage v w = p.stage y g := ⟨y,g,rfl⟩
  rw [dite_eq_left h]
  obtain ⟨w,e⟩ := Classical.choose_spec h
  rw [(p.stage_inj a e).1]

variable [Fintype β]

def Pattern.system (m : ℕ) [NeZero m] : CubeFamily (Place α ι m) :=
  univ.image fun t : β × Sheet ι m => p.stage t.1 t.2

lemma Pattern.stage_mem (y : β) (g : Sheet ι m) :
    p.stage y g ∈ p.system m := mem_image.mpr ⟨(y,g),mem_univ _,rfl⟩

lemma Pattern.from_system {X : Finset (Place α ι m)} (h : X ∈ p.system m) :
    ∃ y g, p.stage y g = X := by
  obtain ⟨⟨y,g⟩,_,e⟩ := mem_image.mp h
  exact ⟨y,g,e⟩

lemma Pattern.linear {V : Finset (Place α ι m)} (P : CubeFamily (Place α ι m))
    (a : P ⊆ p.system m) : SimpleLinks V P := by
  intro x _ z ez
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨u,v⟩ := mem_filter.mp hx
  obtain ⟨w,t⟩ := mem_filter.mp hy
  obtain ⟨X,hX,rfl⟩ := mem_image.mp u
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp w
  obtain ⟨hX,c⟩ := mem_filter.mp hX
  obtain ⟨hY,d⟩ := mem_filter.mp hY
  obtain ⟨y,g,rfl⟩ := p.from_system (a hX)
  obtain ⟨y',g',rfl⟩ := p.from_system (a hY)
  obtain ⟨rfl,rfl⟩ := p.unique_stage (mem_erase.mp ez).1 (mem_of_mem_erase v) c
    (mem_of_mem_erase t) d
  rfl

lemma Pattern.line_profile (a : Good q) {X : Finset (Place α ι m)} (e : X ∈ p.system m) :
    Profile X (fun x => p.mark x.1)
      q.k (q.h+digit (p.label X).1) (q.h+digit (p.label X).2) := by
  obtain ⟨v,h,rfl⟩ := p.from_system e
  rw [p.label_eq a]
  exact p.stage_profile _ _

lemma Pattern.point_profile (a : Good q) (x : α) (g : Sheet ι m) :
    Profile ((p.system m).filter ((x,g,0) ∈ ·)) p.label
      (q.deg (p.mark x)) (q.t (p.mark x)) (q.w (p.mark x)) := by
  refine (p.point x).transfer (fun i => p.stage (p.line i) (g-p.offset m i)) ?_ ?_ ?_ ?_
  · intro i h
    refine mem_filter.mpr ⟨p.stage_mem ..,(p.on_stage ..).mpr ⟨i,rfl,?_⟩⟩
    simp only [Pattern.pin,(mem_filter.mp h).2,sub_add_cancel]
  · intro i _ j _ h
    exact p.offset_inj m (sub_right_inj.mp (p.stage_inj a h).2)
  · intro X h
    obtain ⟨b,c⟩ := mem_filter.mp h
    obtain ⟨y,h',rfl⟩ := p.from_system b
    obtain ⟨i,rfl,j⟩ := (p.on_stage ..).mp c
    have r : h'+p.offset m i=g := congrArg (fun a => a.2.1) j
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst j⟩,by rw [← r,add_sub_cancel_right]⟩
  intro i _
  exact (p.label_eq a ..).symm

end Frankl.FourLevels
