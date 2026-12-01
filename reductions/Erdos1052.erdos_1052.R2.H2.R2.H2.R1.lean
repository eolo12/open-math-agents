import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1 of step H2 of Erdos1052.erdos_1052.R2.H2.R2
-- Splits the pair bound for a shift 1+q (q ∈ S) into the case of two distinct primes of 1+q
-- that both lie in S (H1, the remaining hard case) and everything else (H2, where the bound
-- max c 2 works: the prime 2 is at most 2, an odd prime of 1+q outside S must divide c, and
-- the diagonal case p = r ∈ S would give p^2 on the left of the identity but only p on the
-- right).

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 1+q → p ∈ S → r ∈ S → p ≠ r →
        min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 1+q →
      ¬ (p ∈ S ∧ r ∈ S ∧ p ≠ r) → min p r ≤ max c 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h1 c hc hpow
  refine ⟨max B (max c 2), ?_⟩
  intro a S b u ha hcard hsub hS heq q hq p r hp hr hpr
  by_cases hhard : p ∈ S ∧ r ∈ S ∧ p ≠ r
  · exact le_trans (hB a S ha hcard hsub hS heq q hq p r hp hr hpr hhard.1 hhard.2.1 hhard.2.2)
      (Nat.le_max_left _ _)
  · exact le_trans (h2 c hc hpow a S ha hcard hsub hS heq q hq p r hp hr hpr hhard)
      (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1
