module

public import Frankl.LiftComponent

/-!
# Every component passes through all the cyclic labels
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {q : Index} (p : Pattern q ι α β) {m : ℕ} [NeZero m]

lemma Pattern.progress (a : Good q) (x : α) :
    ∃ i j : ι, p.pt i = x ∧ p.line j = p.line i ∧
      (p.offset m i).1=0 ∧ (p.offset m j).1=1 := by
  obtain ⟨l,r,_⟩ := a.bounds (p.mark x)
  obtain ⟨i,h,e⟩ := (p.point x).present l r (!(p.mark x).1)
  have hx := (mem_filter.mp h).2
  have b := digit_bit (p.kind (p.line i)).1
  have c : 0 < q.h+digit (p.kind (p.line i)).1 := by
    rcases b with t|t <;> linarith only [a.size,t]
  have d : q.h+digit (p.kind (p.line i)).1 < q.k := by
    rw [Index.k]
    rcases b with t|t <;> linarith only [a.size,t]
  obtain ⟨j,s,t⟩ := (p.edge (p.line i)).present c d (p.kind (p.line i)).1
  have g := (mem_filter.mp s).2
  refine ⟨i,j,hx,g,?_,?_⟩
  · change (p.kind (p.line i)).1 = _ at e
    simp [Pattern.offset,hx,e]
  change (p.mark (p.pt j)).1 = _ at t
  simp [Pattern.offset,g,t]

variable [Fintype β]

lemma Pattern.used (a : Good q) (x : α) (g : Sheet ι m) :
    (x,g,0) ∈ (p.system m).biUnion id := by
  obtain ⟨i,_,rfl,_⟩ := p.progress (m:=m) a x
  exact mem_biUnion.mpr ⟨_,p.stage_mem (p.line i) (g-p.offset m i),
    (p.on_stage ..).mpr ⟨i,rfl,by simp only [Pattern.pin,sub_add_cancel]⟩⟩

lemma Pattern.on_ground {x : Place α ι m} (a : x ∈ (p.system m).biUnion id) :
    x.2.2=0 := by
  obtain ⟨X,b,h⟩ := mem_biUnion.mp a
  obtain ⟨y,g,rfl⟩ := p.from_system b
  obtain ⟨i,_,rfl⟩ := (p.on_stage ..).mp h
  rfl

variable {V : Finset (Place α ι m)}

lemma Pattern.advance (a : Good q) (b : V ⊆ (p.system m).biUnion id)
    (h : Sealed (p.system m) V) (x : Place α ι m) (hx : x ∈ V) :
    ∃ y ∈ V, y.2.1.1 = x.2.1.1+1 := by
  obtain ⟨x,g,z⟩ := x
  have hz : z = 0 := p.on_ground (b hx)
  subst z
  obtain ⟨i,j,rfl,e,c,d⟩ := p.progress (m:=m) a x
  let u := g-p.offset m i
  have h1 : (p.pt i,g,0) ∈ p.stage (p.line i) u :=
    (p.on_stage ..).mpr ⟨i,rfl,by simp only [u,Pattern.pin,sub_add_cancel]⟩
  have h2 : p.pin u j ∈ p.stage (p.line i) u := (p.on_stage ..).mpr ⟨j,e,rfl⟩
  refine ⟨_,h _ hx _ (p.stage_mem ..) h1 h2,?_⟩
  change g.1-(p.offset m i).1+(p.offset m j).1 = g.1+1
  rw [c,d,sub_zero]

lemma Pattern.large (a : Good q) (b : V ⊆ (p.system m).biUnion id)
    (h : Sealed (p.system m) V) (n : V.Nonempty) : m ≤ #V := by
  obtain ⟨x,hx⟩ := n
  have reach (i : ℕ) : ∃ y ∈ V, y.2.1.1=x.2.1.1+i := by
    induction i with
    | zero => exact ⟨x,hx,by simp⟩
    | succ i ih =>
      obtain ⟨z,hz,v⟩ := ih
      obtain ⟨y,hy,u⟩ := p.advance a b h z hz
      exact ⟨y,hy,by rw [u,v,Nat.cast_succ,add_assoc]⟩
  have r : univ ⊆ V.image (fun y => y.2.1.1) := by
    intro z _
    obtain ⟨y,hy,u⟩ := reach (z-x.2.1.1).val
    exact mem_image.mpr ⟨y,hy,by rw [u,ZMod.natCast_zmod_val,add_sub_cancel]⟩
  simpa [ZMod.card] using (card_le_card r).trans card_image_le

end Frankl.FourLevels
