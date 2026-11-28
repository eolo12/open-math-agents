import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2
import Mathlib

-- Credit: @eolo12
-- The exponential-versus-power comparison adapts the checked argument of
-- @Raimo33 for Erdos142.erdos_142.variants.lower.R1.H2.R3.H2.

open Real Filter

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2.H2 := by
  intro C c e hC hc he
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let d : ℝ := c * Real.log 4 ^ e
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos hc (Real.rpow_pos_of_pos hlog4 _)
  have ht : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ e) atTop atTop :=
    (Real.tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h1 := ((Real.tendsto_exp_mul_div_rpow_atTop ((2 : ℝ) / e) d hd).comp ht).eventually_ge_atTop C
  have hs : Summable (fun j : ℕ ↦ ((j : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [h1, eventually_gt_atTop (0 : ℕ)] with j hj hj0
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
  simp only [Function.comp] at hj
  have hpow : ((j : ℝ) ^ e) ^ ((2 : ℝ) / e) = (j : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hjpos.le]
    congr 1
    field_simp
  rw [hpow] at hj
  have hp : 0 < (j : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hjpos _
  rw [le_div_iff₀ hp] at hj
  have harg : -c * ((j : ℝ) * Real.log 4) ^ e = -d * (j : ℝ) ^ e := by
    rw [Real.mul_rpow hjpos.le hlog4.le]
    dsimp [d]
    ring
  have hgoal : C * Real.exp (-d * (j : ℝ) ^ e) ≤ 1 / ((j : ℝ) ^ (2 : ℝ)) := by
    rw [le_div_iff₀ hp, neg_mul, Real.exp_neg]
    have hE : 0 < Real.exp (d * (j : ℝ) ^ e) := Real.exp_pos _
    calc
      C * (Real.exp (d * (j : ℝ) ^ e))⁻¹ * (j : ℝ) ^ (2 : ℝ) =
          (C * (j : ℝ) ^ (2 : ℝ)) / Real.exp (d * (j : ℝ) ^ e) := by field_simp
      _ ≤ Real.exp (d * (j : ℝ) ^ e) / Real.exp (d * (j : ℝ) ^ e) := by gcongr
      _ = 1 := div_self hE.ne'
  rw [Real.norm_of_nonneg (by positivity), harg]
  simpa [one_div] using hgoal
