import Mathlib
import Target

namespace MurthyIntervals

/-- Eligibility in the frozen greedy rule, with the positive cutoff explicit. -/
def Eligible (xs : List ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ∉ xs ∧ Squarefree (xs.sum + k)

private theorem next_eligible (xs : List ℕ) : Eligible xs (murthyNext xs) := by
  apply Nat.sInf_mem (s := {k | Eligible xs k})
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * xs.sum + 1)
  have hlarge : xs.sum < p - xs.sum := by omega
  have hfresh : p - xs.sum ∉ xs :=
    fun h => (not_le_of_gt hlarge) (List.le_sum_of_mem h)
  refine ⟨p - xs.sum, by omega, hfresh, ?_⟩
  simpa only [Nat.add_sub_of_le (show xs.sum ≤ p by omega)] using hprime.squarefree

private theorem prefix_iff {k n : ℕ} :
    k ∈ murthyPrefix n ↔ ∃ j < n, murthyTerm j = k := by
  induction n with
  | zero => simp [murthyPrefix]
  | succ n ih =>
    change k ∈ murthyTerm n :: murthyPrefix n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self _, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl rfl

private theorem term_injective : Function.Injective murthyTerm := by
  intro i j he
  rcases lt_trichotomy i j with hij | h | hji
  · exact ((next_eligible (murthyPrefix j)).2.1
      (prefix_iff.mpr ⟨i, hij, he⟩)).elim
  · exact h
  · exact ((next_eligible (murthyPrefix i)).2.1
      (prefix_iff.mpr ⟨j, hji, he.symm⟩)).elim

/-- A bound-exceeding stage lies in the first B+1 choices. -/
theorem exists_term_gt (B : ℕ) : ∃ n ≤ B, B < murthyTerm n := by
  classical
  by_contra! h
  let terms := (Finset.range (B + 1)).image murthyTerm
  have hsub : terms ⊆ Finset.Icc 1 B := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_Icc.mpr ⟨(next_eligible (murthyPrefix n)).1, h n ?_⟩
    have := Finset.mem_range.mp hn
    omega
  have hb := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ term_injective, Finset.card_range, Nat.card_Icc] at hb
  omega

/-- Each squarefree offset below a larger greedy choice has already occurred. -/
theorem attained_before_of_squarefree_offset {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < murthyTerm n)
    (hsq : Squarefree ((murthyPrefix n).sum + k)) :
    ∃ j < n, murthyTerm j = k := by
  apply prefix_iff.mp
  by_contra hf
  exact (not_le_of_gt hkn) (Nat.sInf_le (s := {k | Eligible (murthyPrefix n) k})
    ⟨hk, hf, hsq⟩)

/-- A single early stage certifies simultaneous coverage of all its squarefree offsets. -/
theorem one_stage_covers_its_squarefree_offsets (B : ℕ) :
    ∃ n ≤ B, ∀ k, 1 ≤ k → k ≤ B → Squarefree ((murthyPrefix n).sum + k) →
      ∃ j < n, murthyTerm j = k := by
  obtain ⟨n, hn, hnlarge⟩ := exists_term_gt B
  exact ⟨n, hn, fun _ hk hB => attained_before_of_squarefree_offset hk (hB.trans_lt hnlarge)⟩

/-- Apply any squarefree theorem on a translated interval. The witness is an
    actual frozen sequence value at an index strictly below the stage. -/
theorem translated_interval_hit {B X H : ℕ} (hX : 1 ≤ X) (hwindow : X + H ≤ B)
    (hSF : ∀ n ≤ B, ∃ t, Squarefree t ∧
      (murthyPrefix n).sum + X ≤ t ∧ t ≤ (murthyPrefix n).sum + X + H) :
    ∃ k ∈ Finset.Icc X (X + H), ∃ j < B, murthyTerm j = k := by
  obtain ⟨n, hn, hcover⟩ := one_stage_covers_its_squarefree_offsets B
  obtain ⟨t, hsq, htlo, hthi⟩ := hSF n hn
  let k := t - (murthyPrefix n).sum
  have hlo : X ≤ k := by omega
  have hhi : k ≤ X + H := by omega
  have hsum : (murthyPrefix n).sum + k = t := by omega
  obtain ⟨j, hj, he⟩ := hcover k (hX.trans hlo) (hhi.trans hwindow) (hsum ▸ hsq)
  exact ⟨k, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, j, hj.trans_le hn, he⟩

#print axioms exists_term_gt
#print axioms one_stage_covers_its_squarefree_offsets
#print axioms translated_interval_hit

end MurthyIntervals
