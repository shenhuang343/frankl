module

public import Frankl.ExteriorProfile
public import Frankl.JointRow

/-!
# Two operations on the minimum possible maximum frequency
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma degree_mono (h : A ⊆ H) (i : α) : degree A i ≤ degree H i :=
  card_le_card (filter_subset_filter _ h)

lemma Profile.relax {s : ℕ} (p : Profile α n t) (v : t ≤ s) : Profile α n s := by
  obtain ⟨H,c,d,r⟩ := p
  exact ⟨H,c,d,fun i => (r i).trans v⟩

lemma Profile.trim (p : Profile α n t) (v : k ≤ n) : Profile α k t := by
  obtain ⟨H,c,d,r⟩ := p
  obtain ⟨A,h,a⟩ := JointRow.initial (P:=H) (s:=n-k) (by omega)
  refine ⟨H \ A,?_,by rw [card_sdiff_of_subset h.1,d,a];omega,
    fun i => (degree_mono sdiff_subset i).trans (r i)⟩
  intro X x Y y
  obtain ⟨u,b⟩ := mem_sdiff.mp x
  exact mem_sdiff.mpr ⟨c _ u _ (mem_sdiff.mp y).1,fun j => b (h.2 _ j _ u subset_union_left)⟩

lemma box_degree (a : H ⊆ U.powerset) (b : K ⊆ V.powerset) (v : Disjoint U V) (x : i ∈ U) :
    degree (box H K) i = degree H i * #K := by
  have f : (box H K).filter (i ∈ ·) = box (H.filter (i ∈ ·)) K := by
    ext T
    constructor
    · intro t
      obtain ⟨s,u⟩ := mem_filter.mp t
      obtain ⟨X,j,Y,y,rfl⟩ := box_elim s
      have w : i ∉ Y := fun z => disjoint_left.mp v x (mem_powerset.mp (b y) z)
      exact box_intro (mem_filter.mpr ⟨j,(mem_union.mp u).resolve_right w⟩) y
    intro t
    obtain ⟨X,j,Y,y,rfl⟩ := box_elim t
    exact mem_filter.mpr ⟨box_intro (mem_filter.mp j).1 y,mem_union_left _ (mem_filter.mp j).2⟩
  exact (congrArg card f).trans (box_card v ((filter_subset ..).trans a) b)

theorem Profile.product [Infinite α] {m s : ℕ} (p : Profile α n t) (q : Profile α m s)
    (h : 2 ≤ n) (w : 2 ≤ m) : Profile α (n*m) (max (t*m) (s*n)) := by
  obtain ⟨U,A,_,a⟩ := p.off h ∅
  obtain ⟨V,C,d,b⟩ := q.off w U
  refine ⟨box A C,box_closed a.closed b.closed,by rw [box_card d a.fit b.fit,a.size,b.size],?_⟩
  intro i
  by_cases v : i ∈ U
  · rw [box_degree a.fit b.fit d v,b.size]
    exact (Nat.mul_le_mul_right _ (a.bound i)).trans (le_max_left ..)
  by_cases l : i ∈ V
  · rw [box_symm,box_degree b.fit a.fit d.symm l,a.size]
    exact (Nat.mul_le_mul_right _ (b.bound i)).trans (le_max_right ..)
  rw [no_degree (A:=box A C) (i:=i) (fun _ x y =>
    (mem_union.mp (mem_powerset.mp (box_fit a.fit b.fit x) y)).elim v l)]
  exact Nat.zero_le _


end Frankl.Exterior
