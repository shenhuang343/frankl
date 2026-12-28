module

public import Frankl.UniformFailure

/-!
# Cut bounds on fibres of a product
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {s t : ℝ}

lemma sections (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (h : H ⊆ box A B) (Z : Finset α) : fibre H V Z ⊆ A := by
  intro T t
  obtain ⟨X,x,rfl⟩ := mem_image.mp t
  obtain ⟨U,u,Y,y,rfl⟩ := box_elim (h (mem_filter.mp x).1)
  rw [pair_left d (mem_powerset.mp (a u)) (mem_powerset.mp (b y))]
  exact u

lemma rising_section (r : Rising (V ∪ W) H) (Z : Finset α) : Rising V (fibre H V Z) := by
  intro T t j hj
  obtain ⟨X,x,rfl⟩ := mem_image.mp t
  obtain ⟨a,b⟩ := mem_filter.mp x
  have e : insert j X \ V = Z := by
    rw [← b]
    ext k
    by_cases g : k = j <;> simp [g,hj]
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨r _ a j (mem_union_left _ hj),e⟩,by
    ext k
    by_cases g : k = j <;> simp [g,hj]⟩

lemma fibre_total (H : CubeFamily α) (V : Finset α) :
    ∑ Z ∈ H.image (fun x => x \ V), (#(fibre H V Z) : ℝ) = #H := by
  simpa using trace_sum H V (fun _ => 1)

theorem one_block (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (p : SingleFace.Pays V q s A) (h : H ⊆ box A B) (r : Rising (V ∪ W) H) :
    s * #H ≤ score V q H := by
  rw [distribute,← fibre_total H V,mul_sum]
  refine sum_le_sum fun Z _ => ?_
  have u := sections d a b h Z
  have v := rising_section r Z
  rw [← cost_eq (u.trans a) v]
  exact p _ u v

theorem sum_pays (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (p : SingleFace.Pays V q s A) (o : SingleFace.Pays W q t B) :
    SingleFace.Pays (V ∪ W) q (s+t) (box A B) := by
  intro H h r
  have f := one_block d a b p h r
  rw [cost_eq (h.trans (box_fit a b)) r,score,sum_union d,add_mul]
  rw [box_symm] at h
  rw [union_comm] at r
  exact add_le_add f (one_block d.symm b a o h r)

lemma product_rising (p : Rising V A) (o : Rising W B) :
    Rising (V ∪ W) (box A B) := by
  intro T t j hj
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim t
  rcases mem_union.mp hj with u|u
  · rw [← insert_union]
    exact box_intro (p _ x _ u) y
  rw [union_comm,← insert_union,union_comm]
  exact box_intro x (o _ y _ u)

lemma sub_box (h : H ⊆ A) (k : K ⊆ B) : box H K ⊆ box A B := by
  intro Z z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  exact box_intro (h x) (k y)

end Frankl.FactorCosts
