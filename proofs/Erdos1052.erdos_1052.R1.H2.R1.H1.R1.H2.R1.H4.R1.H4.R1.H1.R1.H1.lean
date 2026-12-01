import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.

/-!
# Core z^e, a = 2 mod 4, and an Aurifeuillian prime outside the core

The step is vacuous. Write (E) (2^a + 1)(1 + z^e) ∏ (p + 1) = 2^(a+1) z^e ∏ p over the simple
odd primes p (`kernel_balance_one`); here z is not 2, 3 or 5.

* Since a = 2 mod 4, 5 divides 2^a + 1, so 5 is a simple prime, and 3 | 5 + 1.
* Let d | a be prime with d = 5 or 7 (mod 8) and z not dividing 2^(2d) + 1. Since a = 2 d k with
  k odd, 2^(2d) + 1 divides 2^a + 1. With s = (d + 1)/2, 2^(2d) + 1 = (2^d + 2^s + 1)(2^d + 1 - 2^s),
  and modulo 15 one factor is 2 mod 3 and prime to 5. So 2^(2d) + 1 has a prime factor r = 2 mod 3,
  r /= 5, r /= z, and r is a simple prime.
* Then 9 | (5 + 1)(r + 1), which divides ∏ (p + 1), so 9 | ∏ p: impossible.

`kernel_balance_one`, `simple_of_unique_repeated` and `five_dvd_two_pow_add_one` are from the
parent reductions by @adammcarter.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The product of a finset of distinct primes is not divisible by the square of any prime. -/
lemma ez_not_sq_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ S, p := by
  classical
  intro h
  by_cases hqS : q ∈ S
  · rw [← Finset.mul_prod_erase S (fun p => p) hqS] at h
    have h' : q ∣ ∏ p ∈ S.erase q, p := by
      have : q * q ∣ q * ∏ p ∈ S.erase q, p := by simpa [pow_two] using h
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h'
    exact (Finset.ne_of_mem_erase hp)
      ((Nat.prime_dvd_prime_iff_eq hq (hS p (Finset.mem_of_mem_erase hp))).mp hqp).symm
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      ((dvd_pow_self q two_ne_zero).trans h)
    exact hqS (((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp) ▸ hp)

/-- A product of numbers that are `1` mod `3` is `1` mod `3`. -/
theorem ez_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := ez_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

/-- A number that is `2` mod `3` has a prime factor that is `2` mod `3`. -/
theorem ez_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := ez_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega

/-- The Aurifeuillian factorisation of `2 ^ (2 d) + 1` for `d = 2 s - 1`. -/
theorem ez_aurif {d s : ℕ} (hs : d + 1 = 2 * s) :
    (2 ^ d + 2 ^ s + 1) * (2 ^ d + 1 - 2 ^ s) = 2 ^ (2 * d) + 1 := by
  have hsd : s ≤ d + 1 := by omega
  have hle : 2 ^ s ≤ 2 ^ d + 1 := by
    rcases Nat.lt_or_ge s (d + 1) with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show s ≤ d by omega)
      omega
    · have : s = d + 1 := by omega
      subst this
      omega
  have e : (2 : ℤ) ^ (2 * s) = 2 * 2 ^ d := by rw [← hs, pow_succ]; ring
  zify [hle]
  have e2 : (2 : ℤ) ^ (2 * d) = (2 ^ d) ^ 2 := by ring
  have e3 : ((2 : ℤ) ^ s) ^ 2 = 2 * 2 ^ d := by rw [← pow_mul, mul_comm, e]
  rw [e2]
  nlinarith [e3]

theorem ez_pow256 (k : ℕ) : (2 : ℕ) ^ (8 * k) % 15 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem ez_pow16 (k : ℕ) : (2 : ℕ) ^ (4 * k) % 15 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

/-- Step 1: for `d = 5, 7 (mod 8)`, `2 ^ (2 d) + 1` has a prime factor `r = 2 (mod 3)`,
`r ≠ 5`. -/
theorem ez_root {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ r, r.Prime ∧ r ∣ 2 ^ (2 * d) + 1 ∧ r % 3 = 2 ∧ r ≠ 5 := by
  obtain ⟨s, hs⟩ : ∃ s, d + 1 = 2 * s := ⟨(d + 1) / 2, by omega⟩
  have hfac := ez_aurif hs
  have hle : 2 ^ s ≤ 2 ^ d + 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show s ≤ d by omega)
    omega
  rcases hd with hd | hd
  · -- d = 8k + 5, s = 4k + 3: the first factor is 11 mod 15
    obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k + 5 := ⟨d / 8, by omega⟩
    have hs' : s = 4 * k + 3 := by omega
    subst hs'
    have h1 : 2 ^ (8 * k + 5) % 15 = 2 := by
      rw [pow_add, Nat.mul_mod, ez_pow256]; norm_num
    have h2 : 2 ^ (4 * k + 3) % 15 = 8 := by
      rw [pow_add, Nat.mul_mod, ez_pow16]; norm_num
    have hX : (2 ^ (8 * k + 5) + 2 ^ (4 * k + 3) + 1) % 15 = 11 := by omega
    obtain ⟨r, hr, hrd, hr3⟩ := ez_exists_prime_two_mod_three (n := 2 ^ (8 * k + 5) +
      2 ^ (4 * k + 3) + 1) (by omega)
    refine ⟨r, hr, hfac ▸ Dvd.dvd.mul_right hrd _, hr3, ?_⟩
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrd
    omega
  · -- d = 8k + 7, s = 4k + 4: the second factor is 8 mod 15
    obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k + 7 := ⟨d / 8, by omega⟩
    have hs' : s = 4 * (k + 1) := by omega
    subst hs'
    have h1 : 2 ^ (8 * k + 7) % 15 = 8 := by
      rw [pow_add, Nat.mul_mod, ez_pow256]; norm_num
    have h2 := ez_pow16 (k + 1)
    have hY : (2 ^ (8 * k + 7) + 1 - 2 ^ (4 * (k + 1))) % 15 = 8 := by omega
    obtain ⟨r, hr, hrd, hr3⟩ := ez_exists_prime_two_mod_three (n := 2 ^ (8 * k + 7) + 1 -
      2 ^ (4 * (k + 1))) (by omega)
    refine ⟨r, hr, hfac ▸ Dvd.dvd.mul_left hrd _, hr3, ?_⟩
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrd
    omega

/-- Step 2: a prime `r ∉ {3, 5}` dividing `2 ^ (2 d) + 1`, `d` an odd prime, is at least
`4 d + 1`. -/
theorem ez_root_big {r d : ℕ} (hr : r.Prime) (hd : d.Prime) (hd2 : d ≠ 2) (hr3 : r ≠ 3)
    (hr5 : r ≠ 5) (hdvd : r ∣ 2 ^ (2 * d) + 1) : 4 * d + 1 ≤ r := by
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 * d) := dvd_pow_self 2 (by have := hd.two_le; omega)
    exact absurd ((Nat.dvd_add_right h2).mp hdvd) (by norm_num)
  have := Fact.mk hr
  have hz : (2 : ZMod r) ^ (2 * d) = -1 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * d) + 1) r).mpr hdvd
    push_cast at this
    linear_combination this
  have h4d : (2 : ZMod r) ^ (4 * d) = 1 := by
    rw [show 4 * d = 2 * d * 2 by ring, pow_mul, hz]
    norm_num
  have hne1 : (-1 : ZMod r) ≠ 1 := by
    have : Fact (2 < r) := ⟨by have := hr.two_le; omega⟩
    exact ZMod.neg_one_ne_one
  set o := orderOf (2 : ZMod r) with ho
  have ho4d : o ∣ 4 * d := orderOf_dvd_of_pow_eq_one h4d
  have ho2d : ¬ o ∣ 2 * d := by
    intro h
    exact hne1 (hz ▸ (orderOf_dvd_iff_pow_eq_one.mp h))
  have hdo : d ∣ o := by
    by_contra hcon
    have hcop : Nat.Coprime o d :=
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hd).mpr hcon))
    have ho4 : o ∣ 4 := hcop.dvd_of_dvd_mul_right ho4d
    have h16 : (2 : ZMod r) ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp ho4
    have h15 : r ∣ 15 := by
      have : ((15 : ℕ) : ZMod r) = 0 := by
        have : (2 : ZMod r) ^ 4 - 1 = 0 := by rw [h16]; ring
        norm_num at this ⊢
        linear_combination this
      exact (ZMod.natCast_eq_zero_iff 15 r).mp this
    have : r = 3 ∨ r = 5 := by
      have h35 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h35] at h15
      rcases (Nat.Prime.dvd_mul hr).mp h15 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp h)
    rcases this with h | h <;> contradiction
  obtain ⟨u, hu⟩ := hdo
  have hu4 : u ∣ 4 := by
    have hd0 : 0 < d := hd.pos
    rw [hu, show 4 * d = d * 4 by ring] at ho4d
    exact (Nat.mul_dvd_mul_iff_left hd0).mp ho4d
  have hu4' : u = 4 := by
    have hu_le : u ≤ 4 := Nat.le_of_dvd (by norm_num) hu4
    interval_cases u
    · norm_num at hu4
    · exfalso; apply ho2d; rw [hu]; exact ⟨2, by ring⟩
    · exfalso; apply ho2d; rw [hu]; exact ⟨1, by ring⟩
    · norm_num at hu4
    · rfl
  have hor : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one (by
    intro h
    have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
    have := (ZMod.natCast_eq_zero_iff 2 r).mp this
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this))
  have h4 : d * 4 ∣ r - 1 := by rw [← hu4', ← hu]; exact hor
  have h2r := hr.two_le
  have h5 := Nat.le_of_dvd (by omega) h4
  clear ho2d ho4d hor hu hu4 hu4'
  omega

/-- The kill for a core `z ^ e`, `z ∉ {2, 3, 5}`: equation (E) has no solution with
`a = 2 (mod 4)` and a prime factor `d` of `a` with `d = 5, 7 (mod 8)` and `z ∤ 2 ^ (2 d) + 1`. -/
theorem ez_kill {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) {d : ℕ} (hd : d.Prime) (hda : d ∣ a) (hd8 : d % 8 = 5 ∨ d % 8 = 7)
    (hzd : ¬ z ∣ 2 ^ (2 * d) + 1) : False := by
  -- an odd prime other than z dividing 2 ^ a + 1 is a simple prime
  have mem : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ 2 ^ a + 1 → r ∈ P := by
    intro r hr hr2 hrz hd
    have h1 : r ∣ 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p := by
      rw [← E]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
    rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow h)) hrz
    · obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp hrp]
  have h5P : 5 ∈ P := mem 5 Nat.prime_five (by norm_num) (Ne.symm hz5)
    (five_dvd_two_pow_add_one ha)
  have hd2 : d ≠ 2 := by rintro rfl; omega
  obtain ⟨r, hr, hrd, hr3, hr5⟩ := ez_root hd8
  have hrz : r ≠ z := fun h => hzd (h ▸ hrd)
  -- 2 ^ (2 d) + 1 divides 2 ^ a + 1
  obtain ⟨j, hj⟩ := hda
  have hdodd : d % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · omega
    · exfalso
      rw [hj, ht] at ha
      have : (d * (2 * t + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hdodd]
        simp [Nat.add_mod]
      omega⟩
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | h
    · exfalso
      rw [hj, hk, ht] at ha
      have : d * (2 * (t + t)) % 4 = 0 := by
        rw [show d * (2 * (t + t)) = 4 * (d * t) by ring]
        simp
      omega
    · exact h
  have hdiv : 2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hkodd
    rw [one_pow, ← pow_mul] at h
    rwa [show 2 * d * k = a by rw [hj, hk]; ring] at h
  have hrbig := ez_root_big hr hd hd2 (by omega) hr5 hrd
  have hrP : r ∈ P := mem r hr (by omega) hrz (hrd.trans hdiv)
  have h9 : 3 ^ 2 ∣ ∏ p ∈ P, (p + 1) := by
    have hsub : ({5, r} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h5P
      · exact hrP
    have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
    rw [Finset.prod_pair (by omega)] at hpair
    refine dvd_trans ?_ hpair
    rw [pow_two]
    exact Nat.mul_dvd_mul (by norm_num) (by omega)
  have h9' : 3 ^ 2 ∣ 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p := by
    rw [← E]; exact Dvd.dvd.mul_left h9 _
  have hcop : Nat.Coprime (3 ^ 2) (2 ^ (a + 1) * z ^ e) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hz).mpr (Ne.symm hz3))
  exact ez_not_sq_dvd_prod_primes (fun p hp => (hP p hp).1) Nat.prime_three
    (hcop.dvd_of_dvd_mul_left h9')

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  refine ⟨0, fun n h z hz hS _ hzl _ _ _ _ _ _ _ _ _ _ ⟨h4, d, hd, hdm, hd8, hzd⟩ => ?_⟩
  exfalso
  have hz3 : z ≠ 3 := by rintro rfl; revert hzl; decide
  have hz5 : z ≠ 5 := by rintro rfl; revert hzl; decide
  have hz2 : z ≠ 2 := by rintro rfl; revert hzl; decide
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ez_kill hz hz3 hz5 hP E h4 hd hdm hd8 hzd
