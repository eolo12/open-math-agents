import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.

/-!
# Odd core 5^2, a = 2 mod 4, and a prime factor of a that is 5 or 7 mod 8

The step is vacuous. Let d be an odd prime factor of a with d = 5 or 7 (mod 8), so d >= 971.
Since a = 2 d k with k odd, 2^(2d) + 1 divides 2^a + 1.

Step 1 (Aurifeuille). With s = (d + 1)/2, 2^(2d) + 1 = (2^d + 2^s + 1)(2^d + 1 - 2^s). For
d = 7 (mod 8) the second factor is 8 mod 15; for d = 5 (mod 8) the first factor is 11 mod 15.
Either way a factor is 2 mod 3 and prime to 5, so 2^(2d) + 1 has a prime factor r = 2 mod 3,
r /= 5 (`a25_root`).

Step 2 (order). The order of 2 modulo r divides 4d but not 2d, and it is not 4 because r does
not divide 15. So it is 4d, and r >= 4d + 1 >= 3885 (`a25_root_big`).

Step 3. r is a simple prime and 3 divides r + 1, so 3 is a simple prime whose only source is r.

Step 4 (weights). As in the proved odd case (step R1.H2.R1.H1.R1.H2.R1.H1.R1.H1, @aroth01), with
the weight (4/3)(3886/3884) at 3. The fifth factor 5 lies in 2^a + 1 (a = 2 mod 4), so at most
one leaf has 5 | q + 1 and it weighs at most 800/729. The bound is below 2, against `master_gen`.

The lemmas `facts`, `master_gen`, `mersenne_bound`, `setup` and the other imported lemmas are from
the parent reductions by @adammcarter; the weights and the kept-parent lemmas are adapted from the
proof of the odd case by @aroth01.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound
  two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq B_anti one_add_le_B
  five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

/-- The weights: as in the odd case, except `(4/3)(3886/3884)` at `3`. -/
def a25_bw (x : ℕ) : ℚ :=
  if x = 3 then 3886 / 2913
  else if x = 7 then 16 / 13
  else if x = 13 then 14 / 13
  else if x = 19 then 800 / 729
  else if x = 37 then 760 / 729
  else if x = 73 then 740 / 729
  else if x = 31 then 256 / 243
  else if x = 61 then 248 / 243
  else if x = 127 then 1280 / 1269
  else ((x : ℚ) + 1) / ((x : ℚ) - 1)

/-- The product of a finset of distinct primes is not divisible by the square of any prime. -/
lemma a25_not_sq_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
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

/-- An odd prime other than `5` dividing the left side of (E) is a simple prime. -/
theorem a25_prime_dvd_lhs_mem {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hd : r ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1)) : r ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp (hr.dvd_of_dvd_pow h)) hr5
  · obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp hrp]

/-- A product of numbers that are `1` mod `3` is `1` mod `3`. -/
theorem a25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := a25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

/-- A number that is `2` mod `3` has a prime factor that is `2` mod `3`. -/
theorem a25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := a25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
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

/-- Prime divisors of the core `5 ^ 2`. -/
theorem a25_hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ 2 → c ∈ ({5} : Finset ℕ) := fun c hc hd =>
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow hd))

theorem a25_bw_of_ne {x : ℕ} (h1 : x ≠ 3) (h2 : x ≠ 7) (h3 : x ≠ 13) (h4 : x ≠ 19) (h5 : x ≠ 37)
    (h6 : x ≠ 73) (h7 : x ≠ 31) (h8 : x ≠ 61) (h9 : x ≠ 127) :
    a25_bw x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  unfold a25_bw
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9]

theorem a25_bw_big {x : ℕ} (h : 127 < x) : a25_bw x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
  a25_bw_of_ne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem a25_bw_special {x : ℕ} (h : a25_bw x ≠ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    x = 3 ∨ x = 7 ∨ x = 13 ∨ x = 19 ∨ x = 37 ∨ x = 73 ∨ x = 31 ∨ x = 61 ∨ x = 127 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcon
  exact h (a25_bw_of_ne h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem a25_bw_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ a25_bw p ∧ a25_bw p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : a25_bw p = ((p : ℚ) + 1) / ((p : ℚ) - 1)
  · rw [h]
    exact ⟨one_add_le_B hp, le_refl _⟩
  · rcases a25_bw_special h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [a25_bw]

/-- A kept parent beyond `T > 127` carries the default weight, bounded by its value at `T`. -/
theorem a25_step_big {c T p : ℕ} (hT : 127 < T) (hTp : T ≤ p)
    (hnum : (1 + 1 / (c : ℚ)) * (((T : ℚ) + 1) / ((T : ℚ) - 1)) ≤ a25_bw c) :
    (1 + 1 / (c : ℚ)) * a25_bw p ≤ a25_bw c := by
  rw [a25_bw_big (by omega)]
  exact (mul_le_mul_of_nonneg_left (B_anti (by omega) hTp) (by positivity)).trans hnum

/-- The kept parents of `19`: `37`, or at least `151`. -/
theorem a25_next19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c') :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `37`: `73`, or at least `739`. -/
theorem a25_next37 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c') :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `73` are at least `1459`. -/
theorem a25_next73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 73 ≤ c') :
    1459 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `31`: `61`, or at least `619`. -/
theorem a25_next31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 619 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `61` are at least `487`. -/
theorem a25_next61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `127` are at least `2539`. -/
theorem a25_next127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2539 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The weights are consistent along kept edges, given that every simple prime `p` with
`3 ∣ p + 1` is at least `3885`. -/
theorem a25_h4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hr : ∀ p ∈ P, 3 ∣ p + 1 → 3885 ≤ p) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      a25_bw c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * a25_bw p ≤ a25_bw c := by
  intro p hp c hc hd hl hne
  obtain ⟨-, -, F3, -, -, -, F7, F8⟩ := facts hP a25_hK E
  have hpp := (hP p hp).1
  rcases a25_bw_special hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a25_step_big (T := 3885) (by norm_num) (hr p hp hd) (by norm_num [a25_bw])
  · have h13 : 13 ∈ P := F7 13 (by norm_num) (by norm_num) (by simp) (by norm_num)
    obtain rfl : p = 13 :=
      F3 7 (by norm_num) (by norm_num) (by simp) p hp 13 h13 hd (by norm_num)
    norm_num [a25_bw]
  · exact absurd hd (F8 13 (by norm_num) (by norm_num) (by simp) (by norm_num) p hp)
  · rcases a25_next19 hpp hd hl with rfl | h
    · norm_num [a25_bw]
    · exact a25_step_big (T := 151) (by norm_num) h (by norm_num [a25_bw])
  · rcases a25_next37 hpp hd hl with rfl | h
    · norm_num [a25_bw]
    · exact a25_step_big (T := 739) (by norm_num) h (by norm_num [a25_bw])
  · exact a25_step_big (T := 1459) (by norm_num) (a25_next73 hpp hd hl) (by norm_num [a25_bw])
  · rcases a25_next31 hpp hd hl with rfl | h
    · norm_num [a25_bw]
    · exact a25_step_big (T := 619) (by norm_num) h (by norm_num [a25_bw])
  · exact a25_step_big (T := 487) (by norm_num) (a25_next61 hpp hd hl) (by norm_num [a25_bw])
  · exact a25_step_big (T := 2539) (by norm_num) (a25_next127 hpp hd hl) (by norm_num [a25_bw])

/-- The ledger of `5` when `5 ∣ 2 ^ m + 1`: the numbers `p + 1`, `p` in a subset of `P`, hold
at most one factor `5` between them. -/
theorem a25_ledger {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (h5m : 5 ∣ 2 ^ m + 1) {T : Finset ℕ} (hT : T ⊆ P) : ¬ 5 ^ 2 ∣ ∏ p ∈ T, (p + 1) := by
  intro h
  have h1 : 5 ^ 2 ∣ ∏ p ∈ P, (p + 1) :=
    h.trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hT)
  have h2 : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E, show (5 : ℕ) ^ 3 = 5 * 5 ^ 2 by norm_num,
      show (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1)
        = ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) * (1 + 5 ^ 2) by ring]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul h5m h1) _
  have h3 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    have e : 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p = 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
    rw [← e, show (5 : ℕ) ^ 2 * 5 = 5 ^ 3 by norm_num]
    exact h2
  have h4 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h4 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h5p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h5p
    exact h5 (this ▸ hp)

/-- The leaves with `5 ∣ q + 1` weigh at most `w 19` in total. -/
theorem a25_five_leaves {m : ℕ} {P L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (h5m : 5 ∣ 2 ^ m + 1)
    (hLP : L ⊆ P) (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) :
    ∏ q ∈ L.filter (fun q => 5 ∣ q + 1), a25_bw q ≤ 800 / 729 := by
  classical
  have hmem : ∀ q ∈ L.filter (fun q => 5 ∣ q + 1), q ∈ L ∧ 5 ∣ q + 1 :=
    fun q hq => Finset.mem_filter.mp hq
  have huniq : ∀ a ∈ L.filter (fun q => 5 ∣ q + 1), ∀ b ∈ L.filter (fun q => 5 ∣ q + 1),
      a = b := by
    intro a ha b hb
    by_contra hab
    obtain ⟨haL, ha5⟩ := hmem a ha
    obtain ⟨hbL, hb5⟩ := hmem b hb
    have hsub : ({a, b} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact hLP haL
      · rw [h]; exact hLP hbL
    apply a25_ledger hP h5 E h5m hsub
    rw [Finset.prod_pair hab, pow_two]
    exact mul_dvd_mul ha5 hb5
  have hval : ∀ q ∈ L.filter (fun q => 5 ∣ q + 1), a25_bw q ≤ 800 / 729 := by
    intro q hq
    obtain ⟨hqL, hq5⟩ := hmem q hq
    have hqP := hLP hqL
    have hqp := (hP q hqP).1
    have h25 : ¬ 25 ∣ q + 1 := by
      intro h25
      apply a25_ledger hP h5 E h5m (T := {q}) (Finset.singleton_subset_iff.mpr hqP)
      rw [Finset.prod_singleton]
      norm_num
      exact h25
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (hleaf q hqL)
    have hj1 : j = 1 := by
      rcases Nat.lt_or_ge j 2 with hj | hj
      · interval_cases j
        · exfalso
          rw [hkj, pow_zero, mul_one] at hq5
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow hq5)
          omega
        · rfl
      · exfalso
        apply h25
        rw [hkj, show (25 : ℕ) = 5 ^ 2 by norm_num]
        exact Dvd.dvd.mul_left (pow_dvd_pow 5 hj) _
    subst hj1
    rw [pow_one] at hkj
    by_cases hk : k < 4
    · have hq4 : q = 4 ∨ q = 9 ∨ q = 19 ∨ q = 39 := by
        interval_cases k <;> norm_num at hkj <;> omega
      rcases hq4 with rfl | rfl | rfl | rfl
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
      · norm_num [a25_bw]
      · exact absurd hqp (by norm_num)
    · have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h79 : 79 ≤ q := by
        norm_num at h16
        omega
      exact (a25_bw_bounds hqp.two_le).2.trans ((B_anti (by norm_num) h79).trans (by norm_num))
  rcases Finset.eq_empty_or_nonempty (L.filter (fun q => 5 ∣ q + 1)) with h0 | ⟨q, hq⟩
  · rw [h0, Finset.prod_empty]
    norm_num
  · have hs : L.filter (fun q => 5 ∣ q + 1) = {q} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => huniq x hx q hq⟩
    rw [hs, Finset.prod_singleton]
    exact hval q hq

/-- Step 4: equation (E) has no solution with `m = 2 (mod 4)`, `m ≥ 43`, when every simple
prime `p` with `3 ∣ p + 1` is at least `3885`. -/
theorem a25_final {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hm43 : 43 ≤ m) (hr : ∀ p ∈ P, 3 ∣ p + 1 → 3885 ≤ p) : False := by
  classical
  have h5m := five_dvd_two_pow_add_one hm
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP a25_hK (by norm_num) E a25_bw
    (fun p hp => a25_bw_bounds (hP p hp).1.two_le) (a25_h4 hP E hr)
  have hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ q ∈ L, 0 < a25_bw q := fun q hq =>
    lt_of_lt_of_le (by positivity) (a25_bw_bounds (hP q (hLP hq)).1.two_le).1
  have h5part := a25_five_leaves hP h5 E h5m hLP hleaf
  have hMpart : ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), a25_bw q ≤
      (a25_bw 3 * a25_bw 7 * a25_bw 31 * a25_bw 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro q hq
      exact (hP q (hLP (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hq5 (hleaf q hqL c hc h2 hd ▸ hd))
    · intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      exact ⟨hpos q hqL, (a25_bw_bounds (hP q (hLP hqL)).1.two_le).2⟩
    · norm_num [a25_bw]
  have hM0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), a25_bw q :=
    Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le
  have hX : (∏ q ∈ L.filter (fun q => 5 ∣ q + 1), a25_bw q) *
      (∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), a25_bw q) ≤
      (800 / 729) * ((a25_bw 3 * a25_bw 7 * a25_bw 31 * a25_bw 127) * (2048 / 2047)) :=
    mul_le_mul h5part hMpart hM0 (by norm_num)
  rw [Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q + 1) a25_bw] at hX
  have hX0 : (0 : ℚ) ≤ ∏ q ∈ L, a25_bw q := Finset.prod_nonneg fun q hq => (hpos q hq).le
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 43 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm43)
  have hKK : (((1 + 5 ^ 2 : ℕ) : ℚ) / ((5 ^ 2 : ℕ) : ℚ)) = 26 / 25 := by norm_num
  rw [hKK] at hmain
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ q ∈ L, a25_bw q ≤
      (1 + 1 / 2 ^ 43) * (26 / 25) *
        ((800 / 729) * ((a25_bw 3 * a25_bw 7 * a25_bw 31 * a25_bw 127) * (2048 / 2047))) := by
    apply mul_le_mul _ hX hX0 (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    linarith
  have h2 : (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) *
      ((800 / 729) * ((a25_bw 3 * a25_bw 7 * a25_bw 31 * a25_bw 127) * (2048 / 2047))) < 2 := by
    norm_num [a25_bw]
  linarith

/-- The Aurifeuillian factorisation of `2 ^ (2 d) + 1` for `d = 2 s - 1`. -/
theorem a25_aurif {d s : ℕ} (hs : d + 1 = 2 * s) :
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

theorem a25_pow256 (k : ℕ) : (2 : ℕ) ^ (8 * k) % 15 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem a25_pow16 (k : ℕ) : (2 : ℕ) ^ (4 * k) % 15 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

/-- Step 1: for `d = 5, 7 (mod 8)`, `2 ^ (2 d) + 1` has a prime factor `r = 2 (mod 3)`,
`r ≠ 5`. -/
theorem a25_root {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ r, r.Prime ∧ r ∣ 2 ^ (2 * d) + 1 ∧ r % 3 = 2 ∧ r ≠ 5 := by
  obtain ⟨s, hs⟩ : ∃ s, d + 1 = 2 * s := ⟨(d + 1) / 2, by omega⟩
  have hfac := a25_aurif hs
  have hle : 2 ^ s ≤ 2 ^ d + 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show s ≤ d by omega)
    omega
  rcases hd with hd | hd
  · -- d = 8k + 5, s = 4k + 3: the first factor is 11 mod 15
    obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k + 5 := ⟨d / 8, by omega⟩
    have hs' : s = 4 * k + 3 := by omega
    subst hs'
    have h1 : 2 ^ (8 * k + 5) % 15 = 2 := by
      rw [pow_add, Nat.mul_mod, a25_pow256]; norm_num
    have h2 : 2 ^ (4 * k + 3) % 15 = 8 := by
      rw [pow_add, Nat.mul_mod, a25_pow16]; norm_num
    have hX : (2 ^ (8 * k + 5) + 2 ^ (4 * k + 3) + 1) % 15 = 11 := by omega
    obtain ⟨r, hr, hrd, hr3⟩ := a25_exists_prime_two_mod_three (n := 2 ^ (8 * k + 5) +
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
      rw [pow_add, Nat.mul_mod, a25_pow256]; norm_num
    have h2 := a25_pow16 (k + 1)
    have hY : (2 ^ (8 * k + 7) + 1 - 2 ^ (4 * (k + 1))) % 15 = 8 := by omega
    obtain ⟨r, hr, hrd, hr3⟩ := a25_exists_prime_two_mod_three (n := 2 ^ (8 * k + 7) + 1 -
      2 ^ (4 * (k + 1))) (by omega)
    refine ⟨r, hr, hfac ▸ Dvd.dvd.mul_left hrd _, hr3, ?_⟩
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrd
    omega

/-- Step 2: a prime `r ∉ {3, 5}` dividing `2 ^ (2 d) + 1`, `d` an odd prime, is at least
`4 d + 1`. -/
theorem a25_root_big {r d : ℕ} (hr : r.Prime) (hd : d.Prime) (hd2 : d ≠ 2) (hr3 : r ≠ 3)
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
  clear ho2d ho4d hor hu hu4 hu4' hdo
  omega

/-- Steps 1 to 3 combined: every simple prime `p` with `3 ∣ p + 1` is at least `3885`. -/
theorem a25_three_source {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h971 : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ m → 971 ≤ d)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ m) (hd8 : d % 8 = 5 ∨ d % 8 = 7) :
    ∀ p ∈ P, 3 ∣ p + 1 → 3885 ≤ p := by
  have hd2 : d ≠ 2 := by rintro rfl; omega
  have hd971 := h971 d hd hd2 hdm
  obtain ⟨r, hr, hrd, hr3, hr5⟩ := a25_root hd8
  -- 2 ^ (2 d) + 1 divides 2 ^ m + 1
  obtain ⟨j, hj⟩ := hdm
  have hdodd : d % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · omega
    · exfalso
      rw [hj, ht] at hm
      have : (d * (2 * t + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hdodd]
        simp [Nat.add_mod]
      omega⟩
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | h
    · exfalso
      rw [hj, hk, ht] at hm
      have : d * (2 * (t + t)) % 4 = 0 := by
        rw [show d * (2 * (t + t)) = 4 * (d * t) by ring]
        simp
      omega
    · exact h
  have hdiv : 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hkodd
    rw [one_pow, ← pow_mul] at h
    rwa [show 2 * d * k = m by rw [hj, hk]; ring] at h
  have hrm := hrd.trans hdiv
  have hrbig := a25_root_big hr hd hd2 (by omega) hr5 hrd
  have hrP : r ∈ P := a25_prime_dvd_lhs_mem hP E hr (by omega) hr5
    (Dvd.dvd.mul_right (Dvd.dvd.mul_right hrm _) _)
  have hr31 : 3 ∣ r + 1 := by omega
  obtain ⟨-, -, F3, -⟩ := facts hP a25_hK E
  intro p hp h3
  have := F3 3 Nat.prime_three (by norm_num) (by simp) p hp r hrP h3 hr31
  omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hS he h43 h4 h971 ⟨d, hd, hdm, hd8⟩ => ?_⟩
  exfalso
  obtain ⟨hP, h5, E⟩ := setup h hS
  rw [he] at E
  exact a25_final hP h5 E h4 h43 (a25_three_source hP E h4 h971 hd hdm hd8)
