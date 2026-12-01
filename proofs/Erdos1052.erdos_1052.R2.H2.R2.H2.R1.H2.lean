import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R2.H2.R2.H2.R1.
-- Strategy. For q ∈ S the factor 1+q divides ∏ (1+s), hence u ∏ (1+s) = 2 b ∏ s.
-- If p or r is 2, the minimum is at most 2. An odd prime of 1+q outside S divides 2 b ∏ s,
-- so it divides c (it is prime to 2^a and to every element of S), and the minimum is at most c.
-- Otherwise p = r ∈ S, so p^2 divides 2 b ∏ s = 2 b p ∏ (S.erase p), hence p divides
-- 2 b ∏ (S.erase p), which is impossible: p is odd, p ∤ b, and S.erase p consists of other primes.

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2
  intro c hc _ a S b u _ _ _ hSp hE q hq p r hp hr hpr hnot
  have hb : b = 2 ^ a * c := rfl
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by decide)
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  have hlhs : 1 + q ∣ (2 * b) * ∏ s ∈ S, s := by
    rw [← hE]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => 1 + s) hq) _
  -- an odd prime of 1+q outside S divides c
  have key : ∀ x : ℕ, x.Prime → x ≠ 2 → x ∣ 1 + q → x ∉ S → x ∣ c := by
    intro x hx hx2 hxd hxS
    have hdiv := dvd_trans hxd hlhs
    rcases (Nat.Prime.dvd_mul hx).mp hdiv with h | h
    · rcases (Nat.Prime.dvd_mul hx).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp h) hx2
      · rw [hb] at h
        rcases (Nat.Prime.dvd_mul hx).mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp
            (hx.dvd_of_dvd_pow h)) hx2
        · exact h
    · obtain ⟨s, hs, hxs⟩ := (Prime.dvd_finsetProd_iff hx.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hx (hSp s hs).1).mp hxs
      exact absurd (this ▸ hs) hxS
  by_cases hp2 : p = 2
  · exact le_trans (min_le_left p r) (hp2 ▸ Nat.le_max_right c 2)
  by_cases hr2 : r = 2
  · exact le_trans (min_le_right p r) (hr2 ▸ Nat.le_max_right c 2)
  by_cases hpS : p ∈ S
  · by_cases hrS : r ∈ S
    · -- diagonal case: p = r ∈ S is impossible
      have hpr' : p = r := by
        by_contra hne; exact hnot ⟨hpS, hrS, hne⟩
      subst hpr'
      exfalso
      have hpp : p * p ∣ (2 * b * ∏ s ∈ S.erase p, s) * p := by
        have h := dvd_trans hpr hlhs
        rw [← Finset.mul_prod_erase S (fun s => s) hpS] at h
        calc p * p ∣ 2 * b * (p * ∏ s ∈ S.erase p, s) := h
          _ = (2 * b * ∏ s ∈ S.erase p, s) * p := by ring
      have hp1 : p ∣ 2 * b * ∏ s ∈ S.erase p, s :=
        Nat.dvd_of_mul_dvd_mul_right hp.pos hpp
      rcases (Nat.Prime.dvd_mul hp).mp hp1 with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        · exact (hSp p hpS).2 h
      · obtain ⟨s, hs, hps⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
        have := (Nat.prime_dvd_prime_iff_eq hp (hSp s (Finset.mem_of_mem_erase hs)).1).mp hps
        exact (Finset.ne_of_mem_erase hs) this.symm
    · have hrc := key r hr hr2 (dvd_trans (dvd_mul_left r p) hpr) hrS
      exact le_trans (min_le_right p r)
        (le_trans (Nat.le_of_dvd hcpos hrc) (Nat.le_max_left c 2))
  · have hpc := key p hp hp2 (dvd_trans (dvd_mul_right p r) hpr) hpS
    exact le_trans (min_le_left p r)
      (le_trans (Nat.le_of_dvd hcpos hpc) (Nat.le_max_left c 2))
