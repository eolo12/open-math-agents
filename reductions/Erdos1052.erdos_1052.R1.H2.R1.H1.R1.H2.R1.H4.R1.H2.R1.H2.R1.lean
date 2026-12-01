import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1

/-! A reduction file for Erdős Problem 1052 (see the comment below). -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1 (11 the only repeated odd prime, a = v2(n) = 2 mod 4) by the
-- residues mod 8 of the odd prime factors of a.
--
-- H1: some odd prime d of a is 5 or 7 mod 8. Since a = 2 mod 4, 5 divides 2^a + 1, so 5 is a
--   simple prime and 3 | 5 + 1. With s = (d + 1)/2, the Aurifeuillian factorisation
--   2^(2d) + 1 = (2^d + 2^s + 1)(2^d + 1 - 2^s) has a factor that is 2 mod 3 and prime to 5, so
--   2^a + 1 has a prime factor r = 2 mod 3, r >= 4d + 1 > 11. Then r is a simple prime other
--   than 5 and 3 | r + 1: 9 divides the product of the p + 1, which is impossible.
-- H2 (OPEN): every odd prime factor of a is 1 or 3 mod 8.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 →
    n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n →
    (∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ (d % 8 = 5 ∨ d % 8 = 7)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 →
    n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n →
    (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ padicValNat 2 n → d % 8 = 1 ∨ d % 8 = 3) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS hE hE' h4 h20 h28 h7 h13 => ?_⟩
  by_cases hd : ∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ (d % 8 = 5 ∨ d % 8 = 7)
  · exact le_trans (h1 n h hS hE hE' h4 h20 h28 h7 h13 hd) (le_max_left _ _)
  · refine le_trans (h2 n h hS hE hE' h4 h20 h28 h7 h13 fun d hdp hd2 hda => ?_)
      (le_max_right _ _)
    have hodd : d % 2 = 1 := Nat.odd_iff.mp (hdp.odd_of_ne_two hd2)
    by_contra hcon
    exact hd ⟨d, hdp, hda, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
