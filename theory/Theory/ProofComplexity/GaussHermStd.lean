import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Standard Gaussian measures: coisometries, orthogonal splitting, random isometries

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file supports Appendix B ("A direct
Gaussian estimate", the tridiagonalization paragraph) of that paper. The Lean development here was
written from the paper and the published literature. It does not use, and is not derived from, the
Lean code that accompanies the paper.

The paper says of the Householder step only that "the remaining Hermitian block is independent of
the column and invariant under the chosen unitary rotation". This file proves the three abstract
facts about `ProbabilityTheory.stdGaussian` (Mathlib) that make that sentence precise:

* `stdGaussian_map_of_rightInverse`: the image of a standard Gaussian under a coisometry is
  standard Gaussian.
* `stdGaussian_map_add`: a standard Gaussian splits as an independent sum along two orthogonal
  isometric embeddings that together span.
* `stdGaussian_map_randomIsometry`: if `K` embeds `G` isometrically in `E` with adjoint `P`, and
  `T x` is an isometry of `G` chosen measurably from data `c e` that does not depend on the
  `K`-component of `e`, then `e ↦ T (c e) (P e)` maps the standard Gaussian of `E` to that of `G`.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 1
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- The image of a standard Gaussian under a norm-nonincreasing linear map that has a
norm-nonincreasing right inverse (a coisometry) is the standard Gaussian. -/
theorem stdGaussian_map_of_rightInverse (L : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hLR : ∀ y, L (R y) = y) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) (hR : ∀ y, ‖R y‖ ≤ ‖y‖) :
    (stdGaussian E).map L = stdGaussian F := by
  apply Measure.ext_of_charFunDual
  ext ℓ
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have h1 : ‖ℓ.comp L‖ ≤ ‖ℓ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    calc ‖ℓ (L x)‖ ≤ ‖ℓ‖ * ‖L x‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * ‖x‖ := by gcongr; exact hL x
  have h2 : ‖ℓ‖ ≤ ‖ℓ.comp L‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    calc ‖ℓ y‖ = ‖(ℓ.comp L) (R y)‖ := by simp [hLR]
      _ ≤ ‖ℓ.comp L‖ * ‖R y‖ := (ℓ.comp L).le_opNorm _
      _ ≤ ‖ℓ.comp L‖ * ‖y‖ := by gcongr; exact hR y
  rw [le_antisymm h1 h2]

/-- The standard Gaussian of an `L²` product is the product of the standard Gaussians. -/
theorem stdGaussian_prod :
    ((stdGaussian F).prod (stdGaussian G)).map (toLp 2) = stdGaussian (WithLp 2 (F × G)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have h := WithLp.prod_norm_sq_eq_of_L2 t
  have h' : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖(ofLp t).1‖ : ℝ) : ℂ) ^ 2 + ((‖(ofLp t).2‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast h
  congr 1
  rw [h']
  ring

/-- Orthogonal splitting: if `J` and `K` are isometric embeddings with orthogonal ranges that
together span `E`, then `J x + K y` with independent standard Gaussian `x`, `y` is standard
Gaussian on `E`. -/
theorem stdGaussian_map_add (J : F →ₗᵢ[ℝ] E) (K : G →ₗᵢ[ℝ] E)
    (horth : ∀ x y, ⟪J x, K y⟫ = 0) (hsurj : ∀ e, ∃ x y, J x + K y = e) :
    ((stdGaussian F).prod (stdGaussian G)).map (fun p => J p.1 + K p.2) = stdGaussian E := by
  let Φl : WithLp 2 (F × G) →ₗ[ℝ] E :=
    (J.toLinearMap.coprod K.toLinearMap) ∘ₗ (WithLp.linearEquiv 2 ℝ (F × G)).toLinearMap
  have h0 : ∀ z, Φl z = J (ofLp z).1 + K (ofLp z).2 := fun z => rfl
  have hnorm : ∀ z, ‖Φl z‖ = ‖z‖ := by
    intro z
    have h2 : ‖Φl z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [h0, WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, horth, J.norm_map, K.norm_map]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  let Φi : WithLp 2 (F × G) →ₗᵢ[ℝ] E := ⟨Φl, hnorm⟩
  have hs : Function.Surjective Φi := by
    intro e
    obtain ⟨x, y, h⟩ := hsurj e
    exact ⟨toLp 2 (x, y), h⟩
  have key := stdGaussian_map (LinearIsometryEquiv.ofSurjective Φi hs)
  rw [← stdGaussian_prod, Measure.map_map (LinearIsometryEquiv.continuous _).measurable
    (by fun_prop)] at key
  rw [← key]
  rfl

/-- A measurably chosen isometry applied to an independent standard Gaussian gives a standard
Gaussian. -/
theorem map_prod_randomIsometry {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (T : X → G ≃ₗᵢ[ℝ] G)
    (hT : Measurable (fun p : X × G => T p.1 p.2)) :
    (ν.prod (stdGaussian G)).map (fun p : X × G => T p.1 p.2) = stdGaussian G := by
  ext S hS
  rw [Measure.map_apply hT hS, Measure.prod_apply (hT hS)]
  have h : ∀ x, stdGaussian G (Prod.mk x ⁻¹' ((fun p : X × G => T p.1 p.2) ⁻¹' S))
      = stdGaussian G S := by
    intro x
    have hx := stdGaussian_map (T x)
    conv_rhs => rw [← hx]
    rw [Measure.map_apply (T x).continuous.measurable hS]
    rfl
  simp [h]

/-- The Householder principle. Let `K` embed `G` isometrically in `E` with adjoint `P`. Let
`c e` be data that does not see the `K`-component of `e`, and let `T x` be an isometry of `G`
depending measurably on such data. Then `e ↦ T (c e) (P e)` maps the standard Gaussian of `E` to
the standard Gaussian of `G`. -/
theorem stdGaussian_map_randomIsometry (K : G →ₗᵢ[ℝ] E) (P : E →L[ℝ] G)
    (hPK : ∀ x y, ⟪x, K y⟫ = ⟪P x, y⟫)
    {X : Type*} [MeasurableSpace X] (c : E → X) (hc : Measurable c)
    (hcK : ∀ x y, c (x + K y) = c x)
    (T : X → G ≃ₗᵢ[ℝ] G) (hT : Measurable (fun p : X × G => T p.1 p.2)) :
    (stdGaussian E).map (fun e => T (c e) (P e)) = stdGaussian G := by
  set V : Submodule ℝ E := (LinearMap.range K.toLinearMap)ᗮ with hV
  haveI : @BorelSpace V (@UniformSpace.toTopologicalSpace V (@PseudoMetricSpace.toUniformSpace V
      (@SeminormedAddCommGroup.toPseudoMetricSpace V (@NormedAddCommGroup.toSeminormedAddCommGroup V
        V.normedAddCommGroup)))) Subtype.instMeasurableSpace :=
    ⟨(Subtype.borelSpace (V : Set E)).measurable_eq⟩
  have hPKy : ∀ y, P (K y) = y := by
    intro y
    refine ext_inner_right ℝ fun z => ?_
    rw [← hPK, K.inner_map_map]
  have hPV : ∀ v : V, P (v : E) = 0 := by
    intro v
    refine ext_inner_right ℝ fun z => ?_
    rw [← hPK, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ z) v.2
  have hsplit := stdGaussian_map_add (E := E) V.subtypeₗᵢ K
    (fun x y => Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ y) x.2)
    (by
      intro e
      obtain ⟨y, hy, z, hz, rfl⟩ :=
        Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range K.toLinearMap) e
      obtain ⟨y', rfl⟩ := hy
      exact ⟨⟨z, hz⟩, y', add_comm _ _⟩)
  have hmeasJK : Measurable (fun p : V × G => V.subtypeₗᵢ p.1 + K p.2) := by
    have h1 : Measurable (fun p : V × G => (p.1 : E)) := measurable_subtype_coe.comp measurable_fst
    have h2 : Measurable (fun p : V × G => K p.2) := K.continuous.measurable.comp measurable_snd
    exact h1.add h2
  have hmeasT : Measurable (fun e : E => T (c e) (P e)) :=
    hT.comp (hc.prodMk P.continuous.measurable)
  rw [← hsplit, Measure.map_map hmeasT hmeasJK]
  have hfun : (fun e : E => T (c e) (P e)) ∘ (fun p : V × G => V.subtypeₗᵢ p.1 + K p.2)
      = (fun q : X × G => T q.1 q.2) ∘ (Prod.map (fun v : V => c (v : E)) id) := by
    funext p
    show T (c ((p.1 : E) + K p.2)) (P ((p.1 : E) + K p.2)) = T (c (p.1 : E)) p.2
    rw [hcK, map_add, hPV, hPKy, zero_add]
  have hcV : Measurable (fun v : V => c (v : E)) := hc.comp measurable_subtype_coe
  rw [hfun, ← Measure.map_map hT (hcV.prodMap measurable_id), ← Measure.map_prod_map _ _ hcV
    measurable_id, Measure.map_id]
  haveI : IsProbabilityMeasure ((stdGaussian V).map (fun v : V => c (v : E))) :=
    Measure.isProbabilityMeasure_map hcV.aemeasurable
  exact map_prod_randomIsometry _ T hT

end GaussHerm
