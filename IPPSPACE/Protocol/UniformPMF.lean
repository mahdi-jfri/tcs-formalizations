/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Uniform probability mass functions on finite sets and types

Mathlib v4.36.0 replaced `PMF.uniformOfFinset` and `PMF.uniformOfFintype` with
`MeasureTheory.Measure.uniformOfFinset`. This module provides the equivalent `PMF`
constructions via `PMF.ofFinset` and `PMF.ofFintype` so the `PMF`-based protocol
statements keep their exact meaning.
-/

noncomputable section

namespace IPPSPACE

open scoped Classical ENNReal

/-- Uniform probability mass function on a nonempty finite set `s`. -/
def uniformPMFOfFinset {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl fun a ha => ite_eq_left ha, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun a ha => ite_eq_right ha)

@[simp] theorem uniformPMFOfFinset_apply {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformPMFOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem toOuterMeasure_uniformPMFOfFinset_apply {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (t : Set α) :
    (uniformPMFOfFinset s hs).toOuterMeasure t = (s.filter (· ∈ t)).card / (s.card : ℝ≥0∞) := by
  rw [uniformPMFOfFinset, PMF.toOuterMeasure_ofFinset_apply]
  rw [tsum_eq_sum (s := s) fun x hx => by simp [Set.indicator, hx]]
  calc
    ∑ x ∈ s, t.indicator (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) x
        = ∑ x ∈ s, if x ∈ t then (s.card : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          by_cases hxt : x ∈ t <;> simp [Set.indicator, hx, hxt]
    _ = (s.filter (· ∈ t)).card / (s.card : ℝ≥0∞) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform probability mass function on a nonempty finite type `α`. -/
def uniformPMFOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformPMFOfFinset Finset.univ Finset.univ_nonempty

@[simp] theorem uniformPMFOfFintype_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMFOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniformPMFOfFintype, uniformPMFOfFinset_apply]

theorem mem_support_uniformPMFOfFintype {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    a ∈ (uniformPMFOfFintype α).support := by
  rw [PMF.mem_support_iff, uniformPMFOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

theorem toOuterMeasure_uniformPMFOfFintype_apply {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) :
    (uniformPMFOfFintype α).toOuterMeasure s =
      (Fintype.card {x // x ∈ s} : ℝ≥0∞) / Fintype.card α := by
  rw [uniformPMFOfFintype, toOuterMeasure_uniformPMFOfFinset_apply, Finset.card_univ,
    Fintype.card_subtype]

end IPPSPACE
