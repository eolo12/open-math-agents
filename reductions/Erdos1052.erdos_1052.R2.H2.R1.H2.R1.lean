import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1 of step H2 of Erdos1052.erdos_1052.R2.H2.R1
-- Forced-prime obstruction. Fix the core c. Every odd prime outside c that divides
-- sigma*(c) = ∏ (1 + p^e) divides the left side u ∏ (1 + s), hence the right side 2 b ∏ s, so it
-- lies in S; then every odd prime outside c dividing 1 + f for such an f lies in S, and so on.
-- A certificate is a duplicate-free list L of such forced primes, each dividing sigma*(c) times
-- the shifts 1 + x of the earlier entries, together with an odd prime q such that
-- q^(v_q(c) + 1) divides X = sigma*(c) ∏_{x ∈ L} (1 + x), and q^2 divides X when q ∤ c.
-- X divides the right side 2 b ∏ s. If q ∤ c, then q^2 cannot divide it: q is prime to 2 b and
-- S is a set of primes. If q ∣ c, then q ∉ S, so v_q(2 b ∏ s) = v_q(c). So a certified core has
-- no completion at all (H1). H2 keeps the cores without a certificate.
-- Examples: c = 7^2 (q = 5, since 1 + 49 = 2 * 5^2) and most prime powers c = p^e.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 →
    (∃ L : List ℕ, ∃ q : ℕ, L.Nodup ∧
      (∀ i (h : i < L.length), L[i].Prime ∧ L[i] ≠ 2 ∧ ¬ L[i] ∣ c ∧
        L[i] ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          ((L.take i).map (fun x => 1 + x)).prod) ∧
      q.Prime ∧ q ≠ 2 ∧ (q ∣ c ∨ q ^ 2 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod) ∧
      q ^ (c.factorization q + 1) ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 →
    ¬ (∃ L : List ℕ, ∃ q : ℕ, L.Nodup ∧
      (∀ i (h : i < L.length), L[i].Prime ∧ L[i] ≠ 2 ∧ ¬ L[i] ∣ c ∧
        L[i] ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          ((L.take i).map (fun x => 1 + x)).prod) ∧
      q.Prime ∧ q ≠ 2 ∧ (q ∣ c ∨ q ^ 2 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod) ∧
      q ^ (c.factorization q + 1) ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H2 := by
  intro h1 h2 c hc hpow hcard hne 
  by_cases hcert : (∃ L : List ℕ, ∃ q : ℕ, L.Nodup ∧
      (∀ i (h : i < L.length), L[i].Prime ∧ L[i] ≠ 2 ∧ ¬ L[i] ∣ c ∧
        L[i] ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          ((L.take i).map (fun x => 1 + x)).prod) ∧
      q.Prime ∧ q ≠ 2 ∧ (q ∣ c ∨ q ^ 2 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod) ∧
      q ^ (c.factorization q + 1) ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod)
  · exact h1 c hc hpow hcard hne hcert
  · exact h2 c hc hpow hcard hne hcert

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1
