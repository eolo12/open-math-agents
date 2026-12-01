import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.
-- Strategy. Let D = sigma*(c) = ∏ (1 + p^e) over p^e ∥ c. Since b = 2^a c with c odd, D divides
-- u, so D ∏ (1 + s) divides M = 2 b ∏ s. An odd prime outside c dividing M lies in S. By induction
-- along the certificate list L, each entry divides D times the shifts of earlier entries (which lie
-- in S, so their shifts divide ∏ (1 + s)), hence divides M and lies in S. So X = D ∏_{x ∈ L} (1 + x)
-- divides M. If q ∣ c, then q is prime to 2 * 2^a * ∏ s, so q^(v_q(c)+1) divides c: impossible.
-- Otherwise q^2 divides M, q lies in S, and cancelling one q leaves q dividing 2 b ∏ (S.erase q),
-- which is impossible. So the set of exponents is empty.

-- Forced-prime obstruction: a certified core c has no completion.
theorem forced_no_solution {c a : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hE : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (L : List ℕ) (q : ℕ) (hnd : L.Nodup)
    (hL : ∀ i (h : i < L.length), L[i].Prime ∧ L[i] ≠ 2 ∧ ¬ L[i] ∣ c ∧
        L[i] ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          ((L.take i).map (fun x => 1 + x)).prod)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hor : q ∣ c ∨ q ^ 2 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod)
    (hqv : q ^ (c.factorization q + 1) ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
          (L.map (fun x => 1 + x)).prod) : False := by
  set D := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) with hD
  set M := (2 * (2 ^ a * c)) * ∏ p ∈ S, p with hM
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by decide)
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a hc0
  -- sigma*(c) divides u
  have hDu : D ∣ ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by
    have hsub : c.primeFactors ⊆ (2 ^ a * c).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_left c _) hb0
    have heq : D = ∏ p ∈ c.primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
      rw [hD]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
      rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]
    rw [heq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hDM : D * ∏ p ∈ S, (1 + p) ∣ M := by
    rw [← hE]; exact mul_dvd_mul_right hDu _
  -- an odd prime outside c dividing M lies in S
  have memS : ∀ x : ℕ, x.Prime → x ≠ 2 → ¬ x ∣ c → x ∣ M → x ∈ S := by
    intro x hx hx2 hxc hxM
    rcases (Nat.Prime.dvd_mul hx).mp hxM with h | h
    · exfalso
      rcases (Nat.Prime.dvd_mul hx).mp h with h | h
      · exact hx2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp h)
      · rcases (Nat.Prime.dvd_mul hx).mp h with h | h
        · exact hx2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp (hx.dvd_of_dvd_pow h))
        · exact hxc h
    · obtain ⟨s, hs, hxs⟩ := (Prime.dvd_finsetProd_iff hx.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hx (hSp s hs).1).mp hxs
      exact this ▸ hs
  -- shifts of a duplicate-free list inside S divide ∏ (1 + s)
  have listdvd : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x ∈ S) →
      (l.map (fun x => 1 + x)).prod ∣ ∏ p ∈ S, (1 + p) := by
    intro l hl hlS
    rw [← List.prod_toFinset _ hl]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx => hlS x (List.mem_toFinset.mp hx)
  -- every entry of L lies in S
  have allS : ∀ n, ∀ x ∈ L.take n, x ∈ S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      by_cases hn : n < L.length
      · rw [List.take_add_one, List.mem_append] at hx
        rcases hx with hx | hx
        · exact ih x hx
        · have hxe : x = L[n] := by
            rw [List.getElem?_eq_getElem hn] at hx
            simpa using hx
          subst hxe
          obtain ⟨hp, hp2, hpc, hpd⟩ := hL n hn
          apply memS _ hp hp2 hpc
          refine dvd_trans hpd (dvd_trans ?_ hDM)
          exact mul_dvd_mul_left D
            (listdvd _ (hnd.sublist (List.take_sublist _ _)) ih)
      · rw [List.take_of_length_le (by omega)] at hx
        exact ih x (by rw [List.take_of_length_le (by omega)]; exact hx)
  have hLS : ∀ x ∈ L, x ∈ S := by
    intro x hx; exact allS L.length x (by rw [List.take_length]; exact hx)
  have hXM : D * (L.map (fun x => 1 + x)).prod ∣ M :=
    dvd_trans (mul_dvd_mul_left D (listdvd L hnd hLS)) hDM
  by_cases hqc : q ∣ c
  · -- q divides c: then q ∉ S and v_q(M) = v_q(c)
    have hnot : ¬ q ∣ 2 * 2 ^ a * ∏ p ∈ S, p := by
      intro h
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
        have := (Nat.prime_dvd_prime_iff_eq hq (hSp s hs).1).mp hqs
        exact (hSp s hs).2 (this ▸ dvd_mul_of_dvd_right hqc _)
    have hcop : Nat.Coprime (q ^ (c.factorization q + 1)) (2 * 2 ^ a * ∏ p ∈ S, p) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnot)
    have hv : q ^ (c.factorization q + 1) ∣ c * (2 * 2 ^ a * ∏ p ∈ S, p) := by
      have h := dvd_trans hqv hXM
      have e : M = c * (2 * 2 ^ a * ∏ p ∈ S, p) := by rw [hM]; ring
      rwa [e] at h
    exact Nat.pow_succ_factorization_not_dvd hc0 hq (hcop.dvd_of_dvd_mul_right hv)
  have hqd := hor.resolve_left hqc
  have hq2M : q * q ∣ M := by
    rw [← pow_two]
    exact dvd_trans hqd hXM
  have hqS : q ∈ S := memS q hq hq2 hqc (dvd_trans (dvd_mul_right q q) hq2M)
  have hpp : q * q ∣ (2 * (2 ^ a * c) * ∏ s ∈ S.erase q, s) * q := by
    have h := hq2M
    rw [hM, ← Finset.mul_prod_erase S (fun s => s) hqS] at h
    calc q * q ∣ 2 * (2 ^ a * c) * (q * ∏ s ∈ S.erase q, s) := h
      _ = (2 * (2 ^ a * c) * ∏ s ∈ S.erase q, s) * q := by ring
  have hq1 : q ∣ 2 * (2 ^ a * c) * ∏ s ∈ S.erase q, s :=
    Nat.dvd_of_mul_dvd_mul_right hq.pos hpp
  rcases (Nat.Prime.dvd_mul hq).mp hq1 with h | h
  · exact (hSp q hqS).2 ((Nat.Prime.dvd_mul hq).mp h |>.resolve_left
      (fun h2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)))
  · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hq (hSp s (Finset.mem_of_mem_erase hs)).1).mp hqs
    exact (Finset.ne_of_mem_erase hs) this.symm

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H1
  intro c hc _ _ _ ⟨L, q, hnd, hL, hq, hq2, hor, hqv⟩
  apply Set.finite_empty.subset
  rintro a ⟨-, S, -, -, hS, hE⟩
  exact forced_no_solution hc hS hE L q hnd hL hq hq2 hor hqv
