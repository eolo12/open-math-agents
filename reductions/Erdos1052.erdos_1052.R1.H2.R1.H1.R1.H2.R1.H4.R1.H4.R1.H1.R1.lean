import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-! A reduction file for Erdős Problem 1052 (see the comment below). -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1 (z the only repeated odd prime) by the Aurifeuillian class C:
-- a = v2(n) = 2 mod 4 and some prime d | a with d = 5 or 7 mod 8 and z not dividing 2^(2d) + 1.
--
-- H1 (class C): since a = 2 mod 4, 5 divides 2^a + 1, so 5 is a simple prime and 3 | 5 + 1. With
--   s = (d + 1)/2, 2^(2d) + 1 = (2^d + 2^s + 1)(2^d + 1 - 2^s) has a factor that is 2 mod 3 and
--   prime to 5, hence a prime factor r = 2 mod 3, r /= 5, r /= z (z does not divide 2^(2d) + 1).
--   It divides 2^a + 1, so r is a simple prime with 3 | r + 1, and 9 divides the product of the
--   p + 1 but not 2^(a+1) z^e ∏ p.
-- H2 (OPEN): the same statement outside class C.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 16 →
    z ∈ ({41, 73, 113, 157, 167, 173, 199, 307, 449, 599, 607, 617, 643, 743, 811, 937, 967, 1201,
      1213, 1237, 1249, 1277, 1297, 1373, 1579, 1637, 1667, 1747, 1979, 2011, 2027} : Finset ℕ) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1 ∨ (z % 3 = 2 ∧ z ∣ 2 ^ d + 1)) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (padicValNat 2 n % 4 = 2 ∧ ∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ (d % 8 = 5 ∨ d % 8 = 7) ∧
      ¬ z ∣ 2 ^ (2 * d) + 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 16 →
    z ∈ ({41, 73, 113, 157, 167, 173, 199, 307, 449, 599, 607, 617, 643, 743, 811, 937, 967, 1201,
      1213, 1237, 1249, 1277, 1297, 1373, 1579, 1637, 1667, 1747, 1979, 2011, 2027} : Finset ℕ) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1 ∨ (z % 3 = 2 ∧ z ∣ 2 ^ d + 1)) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    ¬ (padicValNat 2 n % 4 = 2 ∧ ∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ (d % 8 = 5 ∨ d % 8 = 7) ∧
      ¬ z ∣ 2 ^ (2 * d) + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n x0 z x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 => ?_⟩
  by_cases hC : (padicValNat 2 n % 4 = 2 ∧ ∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ (d % 8 = 5 ∨ d % 8 = 7) ∧
      ¬ z ∣ 2 ^ (2 * d) + 1)
  · exact le_trans (h1 n x0 z x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 hC) (le_max_left _ _)
  · exact le_trans (h2 n x0 z x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 hC) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
