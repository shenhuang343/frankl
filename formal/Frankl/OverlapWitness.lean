module

public import Frankl.OverlapSharp

/-!
# Realizing the frequency limit and both finite-size corrections
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

lemma Extremal.all_counts (r : Extremal e H k) (t : Fin 4) :
    #(H.filter (e t ∈ ·)) = 41 + 27*k := by
  have u := r.attains.2.2.2 t
  unfold bias at u
  have z := r.size
  omega

theorem examples [Infinite α] (e : Fin 4 ↪ α) (k : ℕ) :
    ∃ H, Joined H ∧ Triples e H ∧ H ∩ (points e).powerset = rename e core ∧
      #H = 82 + 55*k ∧ #(outside e H) = fresh k ∧
      ∀ t, #(H.filter (e t ∈ ·)) = 41 + 27*k := by
  obtain ⟨H,r,p⟩ := sharp e k
  exact ⟨H,r.closed,r.triples,exact_part.mp r.base,r.size,p,r.all_counts⟩

lemma erase_empty_closed (c : Joined H) : Joined (H.erase ∅) := by
  intro X x Y y
  exact mem_erase.mpr ⟨fun v => (mem_erase.mp x).1 (union_eq_empty.mp v).1,
    c _ (mem_of_mem_erase x) _ (mem_of_mem_erase y)⟩

lemma erase_triples (t : Triples e H) : Triples e (H.erase ∅) := by
  exact ⟨mem_erase.mpr ⟨by simp [left],t.1⟩,mem_erase.mpr ⟨by simp [right],t.2⟩⟩

theorem missing_examples [Infinite α] (e : Fin 4 ↪ α) (k : ℕ) :
    ∃ H, Joined H ∧ Triples e H ∧ ∅ ∉ H ∧ #H = 136 + 55*k ∧
      ∀ t, #(H.filter (e t ∈ ·)) = 68 + 27*k := by
  obtain ⟨H,r,_⟩ := sharp e (k+1)
  have y : ∅ ∈ H := exact_in r.base
    (by simpa using (mem_relabel (T:=∅) (e:=e) (B:=core)).mpr (by decide))
  refine ⟨_,erase_empty_closed r.closed,erase_triples r.triples,by simp,
    by rw [card_erase_of_mem y,r.size];omega,?_⟩
  intro t
  have z := same_count (H.erase ∅) (e t)
  rw [insert_erase y,r.all_counts] at z
  omega

theorem asymptotic [Infinite α] (e : Fin 4 ↪ α) {m n : ℕ} (p : 27*n < 55*m) (N : ℕ) :
    ∃ H, Joined H ∧ Triples e H ∧ N ≤ #H ∧
      ∀ t, n * #(H.filter (e t ∈ ·)) < m * #H := by
  let k := 41*n + N + 1
  obtain ⟨H,r,_⟩ := sharp e k
  refine ⟨H,r.closed,r.triples,by rw [r.size];unfold k;omega,?_⟩
  intro t
  rw [r.all_counts,r.size]
  have d := Nat.mul_le_mul_right k (show 27*n+1 ≤ 55*m by omega)
  have s : 41*n < k := by unfold k;omega
  nlinarith only [s,d,Nat.zero_le m]


end Frankl.TwoTriples
