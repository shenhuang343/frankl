module

public import Frankl.CellMatching

/-!
# A bipartite multigraph with the prescribed counts at every vertex
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {β : Type*} {d t w : ℝ}

omit [DecidableEq α] in
lemma Profile.transfer {lab : α → Cell} {tag : β → Cell} {Y : Finset β}
    (p : Profile X lab d t w) (f : α → β)
    (into : ∀ i ∈ X, f i ∈ Y)
    (inj : ∀ i ∈ X, ∀ j ∈ X, f i = f j → i = j)
    (onto : ∀ j ∈ Y, ∃ i, ∃ _ : i ∈ X, f i = j)
    (tags : ∀ i ∈ X, lab i = tag (f i)) : Profile Y tag d t w := by
  have h := card_bij (fun i _ => f i) into inj onto
  refine ⟨by rw [← h,p.size],?_,?_⟩
  · rw [← p.first]
    exact (sum_bij (fun i _ => f i) into inj onto
      (fun i hi => congrArg (fun a : Cell => digit a.1) (tags i hi))).symm
  rw [← p.second]
  exact (sum_bij (fun i _ => f i) into inj onto
    (fun i hi => congrArg (fun a : Cell => digit a.2) (tags i hi))).symm

lemma allocate_real {N : Cell → ℝ} {C : Cell → Cell → ℝ}
    (z : ∀ i, Whole (N i)) (g : ∀ i j, Whole (C i j))
    (d t w : Cell → ℝ) (a : ∀ i, Whole (d i)) (b : ∀ i, Whole (t i))
    (c : ∀ i, Whole (w i))
    (e : ∀ i, (∑ j, C i j)=N i*d i ∧ C i (true,false)+C i (true,true)=N i*t i ∧
      C i (false,true)+C i (true,true)=N i*w i) :
    ∃ p : Allocation (fun i => ⌊N i⌋₊) (fun i j => ⌊C i j⌋₊), ∀ v,
      Profile (univ.filter (fun s => p.owner s = v)) (fun s => s.2.1)
        (d v.1) (t v.1) (w v.1) := by
  have u : ∀ i, Margins (fun j => ⌊C i j⌋₊) (⌊N i⌋₊*⌊d i⌋₊) (⌊N i⌋₊*⌊t i⌋₊)
      (⌊N i⌋₊*⌊w i⌋₊) := by
    intro i
    unfold Margins
    refine ⟨?_,?_,?_⟩ <;>
      apply Nat.cast_injective (R:=ℝ) <;> push_cast <;>
      simp only [fun j => (g i j).cast,(z i).cast,(a i).cast,(b i).cast,(c i).cast]
    · exact (e i).1
    · exact (e i).2.1
    exact (e i).2.2
  obtain ⟨p,f⟩ := allocate (fun i => (z i).pos)
    (fun i => ⌊d i⌋₊) (fun i => ⌊t i⌋₊) (fun i => ⌊w i⌋₊) u
  refine ⟨p,fun v => ?_⟩
  simpa only [(a v.1).cast,(b v.1).cast,(c v.1).cast] using f v

structure Pattern (q : Index) (ι α β : Type) [Fintype ι] [DecidableEq α] [DecidableEq β] where
  pt : ι → α
  line : ι → β
  mark : α → Cell
  kind : β → Cell
  point : ∀ x, Profile (univ.filter (fun i => pt i = x)) (fun i => kind (line i))
    (q.deg (mark x)) (q.t (mark x)) (q.w (mark x))
  edge : ∀ y, Profile (univ.filter (fun i => line i = y)) (fun i => mark (pt i))
    q.k (q.h+digit (kind y).1) (q.h+digit (kind y).2)

noncomputable abbrev Index.count (q : Index) (i c : Cell) := ⌊q.table i c⌋₊
noncomputable abbrev Index.n (q : Index) (i : Cell) := ⌊q.nodes i⌋₊
noncomputable abbrev Index.multiplicity (q : Index) (c : Cell) := ⌊q.edges c⌋₊

variable {q : Index}

lemma Good.point_exists (a : Good q) : Nonempty (Labels q.n) :=
  ⟨⟨(false,false),⟨0,(a.nodes_whole _).pos⟩⟩⟩

theorem Good.pattern (a : Good q) :
    Nonempty (Pattern q (Positions q.count) (Labels q.n) (Labels q.multiplicity)) := by
  obtain ⟨p,h⟩ := allocate_real a.nodes_whole a.table_whole q.deg q.t q.w
    a.degree_whole a.first_whole a.second_whole q.row
  obtain ⟨l,g⟩ := allocate_real (C:=Function.swap q.table) a.edges_whole
    (fun i j => a.table_whole j i) (fun _ => q.k) (fun c => q.h+digit c.1)
    (fun c => q.h+digit c.2) (fun _ => a.ks) (fun _ => a.sizes _) (fun _ => a.sizes _) q.column
  let e := turn q.count
  refine ⟨⟨p.owner,fun i => l.owner (e i),Sigma.fst,Sigma.fst,h,?_⟩⟩
  intro y
  refine (g y).transfer e.symm ?_ (fun _ _ _ _ h => e.symm.injective h) ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [e.apply_symm_apply];exact (mem_filter.mp hi).2⟩
  intro i hi
  exact ⟨e i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,e.symm_apply_apply i⟩

end Frankl.FourLevels
