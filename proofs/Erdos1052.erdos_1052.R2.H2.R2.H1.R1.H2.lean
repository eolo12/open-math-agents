import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R2.H2.R2.H1.R1.
-- Strategy. Since a ≥ 5, 2 is a prime factor of b = 2^a c with exponent a, so 2^a + 1 divides u.
-- A prime q of 2^a + 1 divides u ∏ (1+p) = 2 b ∏ p; it is odd and prime to 2^a, so either q ∣ c
-- or q ∈ S. If p ∉ S or r ∉ S, that prime divides c and min p r ≤ c. Otherwise p = r ∈ S, so
-- p^2 divides 2 b ∏ p = 2 b p ∏ (S.erase p), hence p divides 2 b ∏ (S.erase p), which is impossible:
-- p is odd, p ∤ b, and the elements of S.erase p are primes different from p.

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H2
  intro c hc _ a S b u h5 _ _ hSp hE p r hp hr hpr hnot
  have hb : b = 2 ^ a * c := rfl
  have hc0 : c ≠ 0 := by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_zero) hc
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hb0 : b ≠ 0 := by rw [hb]; exact mul_ne_zero h2a hc0
  have hc2 : ¬ 2 ∣ c := by
    rintro h; exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega))]; norm_num
  -- 2^a + 1 divides u
  have h2mem : 2 ∈ b.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, by rw [hb]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hf2 : b.factorization 2 = a := by
    rw [hb, Nat.factorization_mul h2a hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc2, add_zero]
  have hu : 2 ^ a + 1 ∣ u := by
    have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) h2mem
    simp only [hf2] at this
    rw [add_comm]; exact this
  have hlhs : 2 ^ a + 1 ∣ (2 * b) * ∏ q ∈ S, q := by
    rw [← hE]; exact dvd_mul_of_dvd_left hu _
  -- a prime of 2^a + 1 outside S divides c
  have key : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q ∉ S → q ∣ c := by
    intro q hq hqd hqS
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqd
    have hdiv := dvd_trans hqd hlhs
    rcases (Nat.Prime.dvd_mul hq).mp hdiv with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
      · rw [hb] at h
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
            (hq.dvd_of_dvd_pow h)) hq2
        · exact h
    · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hq (hSp s hs).1).mp hqs
      exact absurd (this ▸ hs) hqS
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  by_cases hpS : p ∈ S
  · by_cases hrS : r ∈ S
    · -- diagonal case: p = r ∈ S is impossible
      have hpr' : p = r := by
        by_contra hne; exact hnot ⟨hpS, hrS, hne⟩
      subst hpr'
      exfalso
      have hpp : p * p ∣ (2 * b * ∏ q ∈ S.erase p, q) * p := by
        have h := dvd_trans hpr hlhs
        rw [← Finset.mul_prod_erase S (fun q => q) hpS] at h
        calc p * p ∣ 2 * b * (p * ∏ q ∈ S.erase p, q) := h
          _ = (2 * b * ∏ q ∈ S.erase p, q) * p := by ring
      have hp1 : p ∣ 2 * b * ∏ q ∈ S.erase p, q :=
        Nat.dvd_of_mul_dvd_mul_right hp.pos hpp
      have hpodd : p ≠ 2 := by
        rintro rfl; exact hodd (dvd_trans (dvd_mul_right 2 2) hpr)
      rcases (Nat.Prime.dvd_mul hp).mp hp1 with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact hpodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        · exact (hSp p hpS).2 h
      · obtain ⟨s, hs, hps⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h
        have := (Nat.prime_dvd_prime_iff_eq hp (hSp s (Finset.mem_of_mem_erase hs)).1).mp hps
        exact (Finset.ne_of_mem_erase hs) this.symm
    · have hrc := key r hr (dvd_trans (dvd_mul_left r p) hpr) hrS
      exact le_trans (min_le_right p r) (Nat.le_of_dvd hcpos hrc)
  · have hpc := key p hp (dvd_trans (dvd_mul_right p r) hpr) hpS
    exact le_trans (min_le_left p r) (Nat.le_of_dvd hcpos hpc)
