import OMAStatements.S_arxiv_2606_18654

/-!
# Two-point rigidity of infinite exchangeable sequences with Gaussian pairs

Proof of Newman Conjecture 1.2 (`OMA.S_arxiv_2606_18654.main`), following the approach of
Yushu Zheng and Qi Zhou (2026), arXiv:2606.25976, streamlined for formalization:

1. Exchangeability and second-moment reduction (`a = 0` degenerate case).
2. `L^2` Cesaro limit operator and multi-product factorization without general de Finetti.
3. Measure-level Hardy uncertainty principle via Phragmen-Lindelof on a narrowed strip and Liouville.
4. Variance-zero argument yielding `‖Φ t ω‖ ^ 2 = exp (-a * t ^ 2 / 2)` almost everywhere.
5. Directing probability measures `η ω` via rational Stieltjes CDF limits.
6. Symmetric Cramer decomposition via Borel-Caratheodory and Cauchy derivative estimates.
7. Pointwise cancellation of the random mean `m ω` and multivariate Gaussianity.
-/

-- Credit: @carterleffen

namespace Arxiv260618654Proof

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal NNReal BigOperators

-- ============================================================================
-- Section 1: Exchangeability and Second-Moment Reduction
-- ============================================================================

section Exchangeability

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma map_comp_injective_eq
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f) :
    μ.map (fun ω (i : Fin k) => X (f i) ω) = μ.map (fun ω (i : Fin k) => X i ω) := by
  set N : ℕ := k + Finset.univ.sup f + 1
  have hkN : ∀ i : Fin k, i.val < N := fun i => by
    have := i.isLt; simp only [N]; omega
  have hfN : ∀ i : Fin k, f i < N := fun i => by
    have := Finset.le_sup (f := f) (Finset.mem_univ i)
    simp only [N]; omega
  let e₁ : Fin k ↪ Fin N :=
    ⟨fun i => ⟨i.val, hkN i⟩, fun i j h => Fin.ext (by simpa using h)⟩
  let e₂ : Fin k ↪ Fin N :=
    ⟨fun i => ⟨f i, hfN i⟩, fun i j h => hf (by simpa using h)⟩
  let S₁ : Finset (Fin N) := Finset.univ.map e₁
  let S₂ : Finset (Fin N) := Finset.univ.map e₂
  let eq₁ : Fin k ≃ {x : Fin N // x ∈ S₁} :=
    Equiv.ofBijective
      (fun i => ⟨e₁ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      ⟨fun i j h => e₁.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  let eq₂ : Fin k ≃ {x : Fin N // x ∈ S₂} :=
    Equiv.ofBijective
      (fun i => ⟨e₂ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      ⟨fun i j h => e₂.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  have hcard_compl : Fintype.card {x : Fin N // x ∉ S₁} = Fintype.card {x : Fin N // x ∉ S₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, S₁, S₂, Finset.card_map]
  let φ_in : {x : Fin N // x ∈ S₁} ≃ {x : Fin N // x ∈ S₂} := eq₁.symm.trans eq₂
  let φ_out : {x : Fin N // x ∉ S₁} ≃ {x : Fin N // x ∉ S₂} := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans
      ((Equiv.sumCongr φ_in φ_out).trans (Equiv.sumCompl (· ∈ S₂)))
  have hσ : ∀ i : Fin k, σ (e₁ i) = e₂ i := by
    intro i
    have hmem : e₁ i ∈ S₁ := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hsymm : (Equiv.sumCompl (· ∈ S₁)).symm (e₁ i) = Sum.inl ⟨e₁ i, hmem⟩ := by
      apply (Equiv.sumCompl (· ∈ S₁)).injective
      simp
    have hφ : φ_in ⟨e₁ i, hmem⟩ = ⟨e₂ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ := by
      change eq₂ (eq₁.symm ⟨e₁ i, hmem⟩) = _
      have heq : eq₁.symm ⟨e₁ i, hmem⟩ = i := by
        apply eq₁.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [heq]
      rfl
    simp [σ, hsymm, hφ]
  let proj : (Fin N → ℝ) → (Fin k → ℝ) := fun v i => v (e₁ i)
  have hproj : Measurable proj :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e₁ i)
  have h1 : Measurable (fun ω (j : Fin N) => X (σ j) ω) :=
    measurable_pi_lambda _ fun j => hX (σ j)
  have h2 : Measurable (fun ω (j : Fin N) => X j ω) :=
    measurable_pi_lambda _ fun j => hX j
  have hmap := congrArg (Measure.map proj) (hexch N σ)
  rw [Measure.map_map hproj h1, Measure.map_map hproj h2] at hmap
  have hL : proj ∘ (fun ω (j : Fin N) => X (σ j) ω) = fun ω (i : Fin k) => X (f i) ω := by
    ext ω i
    simp only [Function.comp_apply, proj, hσ i]
    rfl
  have hR : proj ∘ (fun ω (j : Fin N) => X j ω) = fun ω (i : Fin k) => X i ω := by
    ext ω i
    rfl
  rw [hL, hR] at hmap
  exact hmap

omit [IsProbabilityMeasure μ] in
private lemma map_single_eq
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (i : ℕ) :
    μ.map (X i) = μ.map (X 0) := by
  have h := map_comp_injective_eq hX hexch (k := 1) (fun _ => i)
    (fun a b _ => Subsingleton.elim a b)
  have hproj := congrArg (Measure.map (fun v : Fin 1 → ℝ => v 0)) h
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_pi_lambda _ fun _ => hX i),
    Measure.map_map (measurable_pi_apply 0) (measurable_pi_lambda _ fun j : Fin 1 => hX j.val)] at hproj
  simpa [Function.comp_def] using hproj

omit [IsProbabilityMeasure μ] in
private lemma map_pair_eq
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {i j : ℕ} (hij : i ≠ j) :
    μ.map (fun ω => (X i ω, X j ω)) = μ.map (fun ω => (X 0 ω, X 1 ω)) := by
  let f : Fin 2 → ℕ := ![i, j]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact absurd hab hij
    · exact absurd hab.symm hij
  have h := map_comp_injective_eq hX hexch f hf
  let proj : (Fin 2 → ℝ) → ℝ × ℝ := fun v => (v 0, v 1)
  have hproj_meas : Measurable proj := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hproj := congrArg (Measure.map proj) h
  rw [Measure.map_map hproj_meas (measurable_pi_lambda _ fun r => hX (f r)),
    Measure.map_map hproj_meas (measurable_pi_lambda _ fun r => hX r)] at hproj
  simpa [Function.comp_def, proj, f] using hproj

omit [IsProbabilityMeasure μ] in
private lemma integral_comp_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f)
    {F : (Fin k → ℝ) → E} (hF : Measurable F) :
    ∫ ω, F (fun i => X (f i) ω) ∂μ = ∫ ω, F (fun i => X i ω) ∂μ := by
  have hm1 : Measurable (fun ω (i : Fin k) => X (f i) ω) :=
    measurable_pi_lambda _ fun i => hX (f i)
  have hm2 : Measurable (fun ω (i : Fin k) => X i ω) :=
    measurable_pi_lambda _ fun i => hX i
  rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable,
    map_comp_injective_eq hX hexch f hf,
    integral_map hm2.aemeasurable hF.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
private lemma integral_single_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (i : ℕ) {g : ℝ → E} (hg : Measurable g) :
    ∫ ω, g (X i ω) ∂μ = ∫ ω, g (X 0 ω) ∂μ := by
  rw [← integral_map (hX i).aemeasurable hg.aestronglyMeasurable,
    map_single_eq hX hexch i,
    integral_map (hX 0).aemeasurable hg.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
private lemma integral_pair_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {i j : ℕ} (hij : i ≠ j) {g : ℝ × ℝ → E} (hg : Measurable g) :
    ∫ ω, g (X i ω, X j ω) ∂μ = ∫ ω, g (X 0 ω, X 1 ω) ∂μ := by
  have hm1 : Measurable (fun ω => (X i ω, X j ω)) := (hX i).prodMk (hX j)
  have hm2 : Measurable (fun ω => (X 0 ω, X 1 ω)) := (hX 0).prodMk (hX 1)
  rw [← integral_map hm1.aemeasurable hg.aestronglyMeasurable,
    map_pair_eq hX hexch hij,
    integral_map hm2.aemeasurable hg.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
private lemma memLp_X_two
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (hG : IsGaussian (μ.map fun ω => (X 0 ω, X 1 ω))) (i : ℕ) :
    MemLp (X i) 2 μ := by
  have h0_map : MemLp (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (μ.map fun ω => (X 0 ω, X 1 ω)) :=
    IsGaussian.memLp_dual (μ.map fun ω => (X 0 ω, X 1 ω)) (ContinuousLinearMap.fst ℝ ℝ ℝ) 2
      (by simp)
  have h0 : MemLp (X 0) 2 μ := by
    have := (memLp_map_measure_iff (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.aestronglyMeasurable
      ((hX 0).prodMk (hX 1)).aemeasurable).mp h0_map
    exact this
  have hid : MemLp id 2 (μ.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX 0).aemeasurable).mpr h0
  rw [← map_single_eq hX hexch i] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id (hX i).aemeasurable).mp hid

omit [IsProbabilityMeasure μ] in
private lemma covariance_nonneg
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (hG : IsGaussian (μ.map fun ω => (X 0 ω, X 1 ω))) :
    0 ≤ ∫ ω, X 0 ω * X 1 ω ∂μ := by
  set v : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂μ
  set c : ℝ := ∫ ω, X 0 ω * X 1 ω ∂μ
  have hL2 : ∀ i, MemLp (X i) 2 μ := memLp_X_two hX hexch hG
  have hmul_int : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ :=
    fun i j => (hL2 i).integrable_mul (hL2 j)
  have hsum_nonneg : ∀ N : ℕ, 0 ≤ (N : ℝ) * v + (N : ℝ) * ((N : ℝ) - 1) * c := by
    intro N
    have h0 : 0 ≤ ∫ ω, (∑ i ∈ Finset.range N, X i ω) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have hexpand : (fun ω => (∑ i ∈ Finset.range N, X i ω) ^ 2) =
        fun ω => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, X i ω * X j ω := by
      ext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hexpand, integral_finsetSum] at h0
    · have hinner : ∀ i ∈ Finset.range N,
          ∫ ω, ∑ j ∈ Finset.range N, X i ω * X j ω ∂μ = v + ((N : ℝ) - 1) * c := by
        intro i hi
        rw [integral_finsetSum _ fun j _ => hmul_int i j]
        have hsplit : ∑ j ∈ Finset.range N, ∫ ω, X i ω * X j ω ∂μ =
            (∫ ω, X i ω * X i ω ∂μ) +
              ∑ j ∈ (Finset.range N).erase i, ∫ ω, X i ω * X j ω ∂μ :=
          (Finset.add_sum_erase _ _ hi).symm
        rw [hsplit]
        have hdiag : ∫ ω, X i ω * X i ω ∂μ = v := by
          have := integral_single_eq hX hexch i (g := fun x : ℝ => x ^ 2) (by fun_prop)
          simpa [sq, v] using this
        have hoff : ∀ j ∈ (Finset.range N).erase i, ∫ ω, X i ω * X j ω ∂μ = c := by
          intro j hj
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact integral_pair_eq hX hexch hij (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hi,
          Finset.card_range, nsmul_eq_mul]
        have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (by
          rintro rfl; simp at hi)
        rw [Nat.cast_sub hNpos, Nat.cast_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
      linarith
    · intro i _
      exact integrable_finsetSum _ fun j _ => hmul_int i j
  by_contra hc_neg
  push Not at hc_neg
  obtain ⟨N, hN⟩ := exists_nat_gt (v / (-c) + 1)
  have hpos_negc : 0 < -c := by linarith
  have hN1 : (1 : ℝ) < N := by
    have hv : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
    have : 0 ≤ v / (-c) := div_nonneg hv hpos_negc.le
    linarith
  have h1 : v < ((N : ℝ) - 1) * (-c) := by
    have hlt : v / (-c) < (N : ℝ) - 1 := by linarith
    exact (div_lt_iff₀ hpos_negc).mp hlt
  have hNpos : (0 : ℝ) < N := by linarith
  have h2 := hsum_nonneg N
  nlinarith

omit [IsProbabilityMeasure μ] in
private lemma map_X0_eq_gaussianReal
    (hX : ∀ i, Measurable (X i))
    (hG : IsGaussian (μ.map fun ω => (X 0 ω, X 1 ω)))
    (hm0 : ∫ ω, X 0 ω ∂μ = 0) :
    μ.map (X 0) =
      gaussianReal 0 (⟨∫ ω, (X 0 ω) ^ 2 ∂μ, integral_nonneg fun _ => sq_nonneg _⟩ : ℝ≥0) := by
  have hmap := hG.map_eq_gaussianReal (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hcomp : (μ.map fun ω => (X 0 ω, X 1 ω)).map (ContinuousLinearMap.fst ℝ ℝ ℝ) = μ.map (X 0) := by
    rw [Measure.map_map (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.measurable
      ((hX 0).prodMk (hX 1))]
    rfl
  rw [hcomp] at hmap
  have hmean : ∫ p, (ContinuousLinearMap.fst ℝ ℝ ℝ) p ∂(μ.map fun ω => (X 0 ω, X 1 ω)) = 0 := by
    rw [integral_map ((hX 0).prodMk (hX 1)).aemeasurable
      (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.aestronglyMeasurable]
    exact hm0
  have hvar : variance (ContinuousLinearMap.fst ℝ ℝ ℝ) (μ.map fun ω => (X 0 ω, X 1 ω)) =
      ∫ ω, (X 0 ω) ^ 2 ∂μ := by
    rw [variance_eq_integral (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.aemeasurable, hmean]
    simp only [sub_zero]
    rw [integral_map ((hX 0).prodMk (hX 1)).aemeasurable (by fun_prop)]
    rfl
  rw [hmean, hvar] at hmap
  have hv : 0 ≤ ∫ ω, (X 0 ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hnn : (∫ ω, (X 0 ω) ^ 2 ∂μ).toNNReal = (⟨∫ ω, (X 0 ω) ^ 2 ∂μ, hv⟩ : ℝ≥0) :=
    Real.toNNReal_of_nonneg hv
  rwa [hnn] at hmap

omit [IsProbabilityMeasure μ] in
private lemma map_X0_sub_X1_eq_gaussianReal
    (hX : ∀ i, Measurable (X i))
    (hG : IsGaussian (μ.map fun ω => (X 0 ω, X 1 ω)))
    (hm0 : ∫ ω, X 0 ω ∂μ = 0) (hm1 : ∫ ω, X 1 ω ∂μ = 0) :
    μ.map (fun ω => X 0 ω - X 1 ω) =
      gaussianReal 0
        (⟨∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ, integral_nonneg fun _ => sq_nonneg _⟩ : ℝ≥0) := by
  let L : StrongDual ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  have hmap := hG.map_eq_gaussianReal L
  have hcomp : (μ.map fun ω => (X 0 ω, X 1 ω)).map L = μ.map (fun ω => X 0 ω - X 1 ω) := by
    rw [Measure.map_map L.continuous.measurable ((hX 0).prodMk (hX 1))]
    rfl
  rw [hcomp] at hmap
  have hX0_int : Integrable (X 0) μ := by
    have h := IsGaussian.integrable_dual (μ.map fun ω => (X 0 ω, X 1 ω))
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    exact (integrable_map_measure (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.aestronglyMeasurable
      ((hX 0).prodMk (hX 1)).aemeasurable).mp h
  have hX1_int : Integrable (X 1) μ := by
    have h := IsGaussian.integrable_dual (μ.map fun ω => (X 0 ω, X 1 ω))
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (integrable_map_measure (ContinuousLinearMap.snd ℝ ℝ ℝ).continuous.aestronglyMeasurable
      ((hX 0).prodMk (hX 1)).aemeasurable).mp h
  have hmean : ∫ p, L p ∂(μ.map fun ω => (X 0 ω, X 1 ω)) = 0 := by
    rw [integral_map ((hX 0).prodMk (hX 1)).aemeasurable L.continuous.aestronglyMeasurable]
    change ∫ ω, (X 0 ω - X 1 ω) ∂μ = 0
    rw [integral_sub hX0_int hX1_int, hm0, hm1, sub_self]
  have hvar : variance L (μ.map fun ω => (X 0 ω, X 1 ω)) =
      ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ := by
    rw [variance_eq_integral L.continuous.aemeasurable, hmean]
    simp only [sub_zero]
    rw [integral_map ((hX 0).prodMk (hX 1)).aemeasurable (by fun_prop)]
    rfl
  rw [hmean, hvar] at hmap
  have ha : 0 ≤ ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hnn : (∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ).toNNReal =
      (⟨∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ, ha⟩ : ℝ≥0) :=
    Real.toNNReal_of_nonneg ha
  rwa [hnn] at hmap

omit [IsProbabilityMeasure μ] in
private lemma main_of_a_eq_zero
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (hG : IsGaussian (μ.map fun ω => (X 0 ω, X 1 ω)))
    (hm0 : ∫ ω, X 0 ω ∂μ = 0)
    (ha0 : ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ = 0) :
    ∀ n : ℕ, IsGaussian (μ.map fun ω (i : Fin n) => X i ω) := by
  have hL2 : ∀ i, MemLp (X i) 2 μ := memLp_X_two hX hexch hG
  have hae_eq : ∀ j : ℕ, X j =ᵐ[μ] X 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact Filter.EventuallyEq.rfl
    · have hint : Integrable (fun ω => (X 0 ω - X j ω) ^ 2) μ :=
        ((hL2 0).sub (hL2 j)).integrable_sq
      have hzero : ∫ ω, (X 0 ω - X j ω) ^ 2 ∂μ = 0 := by
        rw [integral_pair_eq hX hexch (Ne.symm hj) (g := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
          (by fun_prop)]
        exact ha0
      have hsq0 : (fun ω => (X 0 ω - X j ω) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).mp hzero
      filter_upwards [hsq0] with ω hω
      simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
      linarith
  intro n
  have hae_vec : (fun ω (i : Fin n) => X i ω) =ᵐ[μ] (fun ω (_ : Fin n) => X 0 ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = X 0 ω :=
      ae_all_iff.mpr fun i => hae_eq i
    filter_upwards [hall] with ω hω
    ext i
    exact hω i
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hmap_eq : μ.map (fun ω (i : Fin n) => X i ω) = (μ.map (X 0)).map L := by
    rw [Measure.map_congr hae_vec, Measure.map_map L.continuous.measurable (hX 0)]
    rfl
  rw [hmap_eq, map_X0_eq_gaussianReal hX hG hm0]
  have : IsGaussian
      (gaussianReal 0 (⟨∫ ω, (X 0 ω) ^ 2 ∂μ, integral_nonneg fun _ => sq_nonneg _⟩ : ℝ≥0)) :=
    isGaussian_gaussianReal _ _
  exact isGaussian_map L

end Exchangeability

-- ============================================================================
-- Section 2: L^2 Cesaro Limit Operator and Multi-Product Factorization
-- ============================================================================

section Cesaro

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

private noncomputable def cesaroFn (X : ℕ → Ω → ℝ) (f : ℝ → ℂ) (N : ℕ) (ω : Ω) : ℂ :=
  Complex.ofReal (((N : ℝ) + 1)⁻¹) * ∑ j ∈ Finset.range (N + 1), f (X j ω)

private lemma measurable_cesaroFn (hX : ∀ i, Measurable (X i)) {f : ℝ → ℂ} (hf : Measurable f)
    (N : ℕ) : Measurable (cesaroFn X f N) := by
  unfold cesaroFn
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hf.comp (hX j))

omit [MeasurableSpace Ω] in
private lemma norm_cesaroFn_le {f : ℝ → ℂ} {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C)
    (N : ℕ) (ω : Ω) : ‖cesaroFn X f N ω‖ ≤ C := by
  unfold cesaroFn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ((N : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), f (X j ω)‖
      ≤ ((N : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (N + 1), ‖f (X j ω)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ((N : ℝ) + 1)⁻¹ * ∑ _j ∈ Finset.range (N + 1), C := by
        gcongr; exact hf _
    _ = C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp

private lemma integral_cesaroFn_mul_conj
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C)
    {N M : ℕ} (hNM : N ≤ M) :
    ∫ ω, cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω) ∂μ =
      Complex.ofReal (((M : ℝ) + 1)⁻¹) * (∫ ω, f (X 0 ω) * starRingEnd ℂ (f (X 0 ω)) ∂μ) +
        (1 - Complex.ofReal (((M : ℝ) + 1)⁻¹)) * (∫ ω, f (X 0 ω) * starRingEnd ℂ (f (X 1 ω)) ∂μ) := by
  set α : ℂ := ∫ ω, f (X 0 ω) * starRingEnd ℂ (f (X 0 ω)) ∂μ
  set β : ℂ := ∫ ω, f (X 0 ω) * starRingEnd ℂ (f (X 1 ω)) ∂μ
  have hprod_int : ∀ j k : ℕ, Integrable (fun ω => f (X j ω) * starRingEnd ℂ (f (X k ω))) μ := by
    intro j k
    refine Integrable.of_bound
      ((hf.comp (hX j)).mul (Complex.continuous_conj.measurable.comp (hf.comp (hX k)))).aestronglyMeasurable
      (C * C) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Complex.norm_conj]
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hf_bdd (X j ω))
    exact mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) hC0
  have hexp : (fun ω => cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω)) =
      fun ω => Complex.ofReal (((N : ℝ) + 1)⁻¹ * ((M : ℝ) + 1)⁻¹) *
        ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (M + 1),
          f (X j ω) * starRingEnd ℂ (f (X k ω)) := by
    ext ω
    simp only [cesaroFn, map_mul, Complex.conj_ofReal, map_sum, Complex.ofReal_mul]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hexp, integral_const_mul, integral_finsetSum]
  · have hinner : ∀ j ∈ Finset.range (N + 1),
        ∫ ω, ∑ k ∈ Finset.range (M + 1), f (X j ω) * starRingEnd ℂ (f (X k ω)) ∂μ =
          α + (M : ℂ) * β := by
      intro j hj
      rw [integral_finsetSum _ fun k _ => hprod_int j k]
      have hjM : j ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hNM 1))
      rw [← Finset.add_sum_erase _ _ hjM]
      have hdiag : ∫ ω, f (X j ω) * starRingEnd ℂ (f (X j ω)) ∂μ = α :=
        integral_single_eq hX hexch j
          (g := fun x : ℝ => f x * starRingEnd ℂ (f x))
          (hf.mul (Complex.continuous_conj.measurable.comp hf))
      have hoff : ∀ k ∈ (Finset.range (M + 1)).erase j,
          ∫ ω, f (X j ω) * starRingEnd ℂ (f (X k ω)) ∂μ = β := by
        intro k hk
        have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
        exact integral_pair_eq hX hexch hjk
          (g := fun p : ℝ × ℝ => f p.1 * starRingEnd ℂ (f p.2))
          ((hf.comp measurable_fst).mul
            (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd)))
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hjM,
        Finset.card_range, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_ne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < N + 1).ne'
    have hM_ne : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < M + 1).ne'
    push_cast
    field_simp
    ring
  · intro j _
    exact integrable_finsetSum _ fun k _ => hprod_int j k

private lemma integral_norm_sq_cesaroFn_sub_le
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C)
    {N M : ℕ} (hNM : N ≤ M) :
    ∫ ω, ‖cesaroFn X f N ω - cesaroFn X f M ω‖ ^ 2 ∂μ ≤ 2 * C ^ 2 / ((N : ℝ) + 1) := by
  set α : ℂ := ∫ ω, f (X 0 ω) * starRingEnd ℂ (f (X 0 ω)) ∂μ
  set β : ℂ := ∫ ω, f (X 0 ω) * starRingEnd ℂ (f (X 1 ω)) ∂μ
  have hβ_conj : starRingEnd ℂ β = β := by
    simp only [β]
    rw [← integral_conj]
    have hswap : (fun ω => starRingEnd ℂ (f (X 0 ω) * starRingEnd ℂ (f (X 1 ω)))) =
        fun ω => f (X 1 ω) * starRingEnd ℂ (f (X 0 ω)) := by
      ext ω
      simp [map_mul, mul_comm]
    rw [hswap]
    exact integral_pair_eq hX hexch (by norm_num : (1 : ℕ) ≠ 0)
      (g := fun p : ℝ × ℝ => f p.1 * starRingEnd ℂ (f p.2))
      ((hf.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd)))
  have hα_conj : starRingEnd ℂ α = α := by
    simp only [α]
    rw [← integral_conj]
    congr 1 with ω
    simp [map_mul, mul_comm]
  have hMN : ∫ ω, cesaroFn X f M ω * starRingEnd ℂ (cesaroFn X f N ω) ∂μ =
      ∫ ω, cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω) ∂μ := by
    have hconj : starRingEnd ℂ (∫ ω, cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω) ∂μ) =
        ∫ ω, cesaroFn X f M ω * starRingEnd ℂ (cesaroFn X f N ω) ∂μ := by
      rw [← integral_conj]
      congr 1 with ω
      simp [map_mul, mul_comm]
    rw [← hconj, integral_cesaroFn_mul_conj hX hexch hf hf_bdd hNM]
    dsimp only [α, β] at hα_conj hβ_conj
    simp [map_add, map_mul, map_sub, hα_conj, hβ_conj]
  have hint_prod : ∀ k₁ k₂ : ℕ,
      Integrable (fun ω => cesaroFn X f k₁ ω * starRingEnd ℂ (cesaroFn X f k₂ ω)) μ := by
    intro k₁ k₂
    refine Integrable.of_bound
      ((measurable_cesaroFn hX hf k₁).mul
        (Complex.continuous_conj.measurable.comp (measurable_cesaroFn hX hf k₂))).aestronglyMeasurable
      (C * C) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_cesaroFn_le hC hf_bdd k₁ ω) (norm_cesaroFn_le hC hf_bdd k₂ ω)
      (norm_nonneg _) hC
  have hint_sub1 : Integrable (fun ω => cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f N ω) -
      cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω)) μ :=
    (hint_prod N N).sub (hint_prod N M)
  have hint_sub2 : Integrable (fun ω => cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f N ω) -
      cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω) -
      cesaroFn X f M ω * starRingEnd ℂ (cesaroFn X f N ω)) μ :=
    hint_sub1.sub (hint_prod M N)
  have hcomplex :
      ∫ ω, (cesaroFn X f N ω - cesaroFn X f M ω) *
        starRingEnd ℂ (cesaroFn X f N ω - cesaroFn X f M ω) ∂μ =
      Complex.ofReal (((N : ℝ) + 1)⁻¹ - ((M : ℝ) + 1)⁻¹) * (α - β) := by
    have hexp : (fun ω => (cesaroFn X f N ω - cesaroFn X f M ω) *
        starRingEnd ℂ (cesaroFn X f N ω - cesaroFn X f M ω)) =
        fun ω => cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f N ω) -
          cesaroFn X f N ω * starRingEnd ℂ (cesaroFn X f M ω) -
          cesaroFn X f M ω * starRingEnd ℂ (cesaroFn X f N ω) +
          cesaroFn X f M ω * starRingEnd ℂ (cesaroFn X f M ω) := by
      ext ω
      simp only [map_sub]
      ring
    rw [hexp,
      integral_add hint_sub2 (hint_prod M M),
      integral_sub hint_sub1 (hint_prod M N),
      integral_sub (hint_prod N N) (hint_prod N M),
      hMN,
      integral_cesaroFn_mul_conj hX hexch hf hf_bdd le_rfl,
      integral_cesaroFn_mul_conj hX hexch hf hf_bdd hNM,
      integral_cesaroFn_mul_conj hX hexch hf hf_bdd le_rfl]
    simp only [Complex.ofReal_sub]
    ring
  have hre : ∫ ω, ‖cesaroFn X f N ω - cesaroFn X f M ω‖ ^ 2 ∂μ =
      (((N : ℝ) + 1)⁻¹ - ((M : ℝ) + 1)⁻¹) * (α.re - β.re) := by
    have hint_all : Integrable (fun ω => (cesaroFn X f N ω - cesaroFn X f M ω) *
        starRingEnd ℂ (cesaroFn X f N ω - cesaroFn X f M ω)) μ :=
      (hint_sub2.add (hint_prod M M)).congr (ae_of_all _ fun ω => by
        dsimp only [Pi.add_apply]; simp only [map_sub]; ring)
    have h1 : (∫ ω, (cesaroFn X f N ω - cesaroFn X f M ω) *
        starRingEnd ℂ (cesaroFn X f N ω - cesaroFn X f M ω) ∂μ).re =
        ∫ ω, ‖cesaroFn X f N ω - cesaroFn X f M ω‖ ^ 2 ∂μ := by
      have hcomm := Complex.reCLM.integral_comp_comm hint_all
      simpa only [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re] using hcomm.symm
    rw [← h1, hcomplex]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
  rw [hre]
  have hα_le : ‖α‖ ≤ C ^ 2 := by
    calc ‖α‖ ≤ ∫ ω, ‖f (X 0 ω) * starRingEnd ℂ (f (X 0 ω))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, C ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun ω => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) hC
      _ = C ^ 2 := by simp
  have hβ_le : ‖β‖ ≤ C ^ 2 := by
    calc ‖β‖ ≤ ∫ ω, ‖f (X 0 ω) * starRingEnd ℂ (f (X 1 ω))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, C ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun ω => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) hC
      _ = C ^ 2 := by simp
  have hdiff_le : α.re - β.re ≤ 2 * C ^ 2 := by
    have h1 : α.re ≤ C ^ 2 := (le_abs_self _).trans ((Complex.abs_re_le_norm α).trans hα_le)
    have h2 : -C ^ 2 ≤ β.re := by linarith [neg_abs_le β.re, (Complex.abs_re_le_norm β).trans hβ_le]
    linarith
  have hinv_nonneg : 0 ≤ ((N : ℝ) + 1)⁻¹ - ((M : ℝ) + 1)⁻¹ := by
    have hle : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNM 1
    exact sub_nonneg.mpr (inv_anti₀ (by positivity) hle)
  have hinv_le : ((N : ℝ) + 1)⁻¹ - ((M : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
    have : (0 : ℝ) ≤ ((M : ℝ) + 1)⁻¹ := by positivity
    linarith
  calc (((N : ℝ) + 1)⁻¹ - ((M : ℝ) + 1)⁻¹) * (α.re - β.re)
      ≤ (((N : ℝ) + 1)⁻¹ - ((M : ℝ) + 1)⁻¹) * (2 * C ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_le hinv_nonneg
    _ ≤ ((N : ℝ) + 1)⁻¹ * (2 * C ^ 2) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = 2 * C ^ 2 / ((N : ℝ) + 1) := by ring

private lemma integral_norm_le_sqrt_integral_norm_sq {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    ∫ ω, ‖g ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hint1 : Integrable (fun ω => ‖g ω‖) μ :=
    memLp_one_iff_integrable.mp (hg.mono_exponent one_le_two).norm
  have hint2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ := hg.norm.integrable_sq
  set S : ℝ := ∫ ω, ‖g ω‖ ^ 2 ∂μ
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  by_cases hS0 : S = 0
  · have hsq0 : (fun ω => ‖g ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint2).mp hS0
    have hg0 : (fun ω => ‖g ω‖) =ᵐ[μ] 0 := by
      filter_upwards [hsq0] with ω hω
      simpa using hω
    rw [integral_congr_ae hg0]
    simp [hS0]
  · set t : ℝ := Real.sqrt S
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm hS0))
    have hpt : ∀ ω : Ω, ‖g ω‖ ≤ t / 2 + ‖g ω‖ ^ 2 / (2 * t) := by
      intro ω
      have hsq : 0 ≤ (‖g ω‖ - t) ^ 2 := sq_nonneg _
      have : 2 * t * ‖g ω‖ ≤ t ^ 2 + ‖g ω‖ ^ 2 := by nlinarith
      rw [show t / 2 + ‖g ω‖ ^ 2 / (2 * t) = (t ^ 2 + ‖g ω‖ ^ 2) / (2 * t) by field_simp]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc ∫ ω, ‖g ω‖ ∂μ
        ≤ ∫ ω, (t / 2 + ‖g ω‖ ^ 2 / (2 * t)) ∂μ :=
          integral_mono hint1 ((integrable_const _).add (hint2.div_const _)) hpt
      _ = t / 2 + S / (2 * t) := by
          rw [integral_add (integrable_const _) (hint2.div_const _), integral_const,
            integral_div]
          simp [S]
      _ = t := by
          have htsq : t ^ 2 = S := Real.sq_sqrt hS
          rw [← htsq]
          field_simp
          ring

private lemma exists_cesaroLim
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (_hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : Ω → ℂ, Measurable g ∧ (∀ ω, ‖g ω‖ ≤ sSup (Set.range fun x => ‖f x‖)) ∧
      Tendsto (fun N => ∫ ω, ‖cesaroFn X f N ω - g ω‖ ∂μ) atTop (𝓝 0) := by
  set B : ℝ := sSup (Set.range fun x => ‖f x‖)
  have hB_nonneg : 0 ≤ B :=
    le_trans (norm_nonneg (f 0))
      (le_csSup ⟨C, by rintro _ ⟨x, rfl⟩; exact hf_bdd x⟩ ⟨0, rfl⟩)
  have hf_B : ∀ x, ‖f x‖ ≤ B :=
    fun x => le_csSup ⟨C, by rintro _ ⟨y, rfl⟩; exact hf_bdd y⟩ ⟨x, rfl⟩
  have hmem : ∀ N : ℕ, MemLp (cesaroFn X f N) 2 μ := fun N =>
    MemLp.of_bound (measurable_cesaroFn hX hf N).aestronglyMeasurable B
      (ae_of_all _ (norm_cesaroFn_le hB_nonneg hf_B N))
  let seq : ℕ → Lp ℂ 2 μ := fun N => (hmem N).toLp (cesaroFn X f N)
  have hdist_sq : ∀ N M : ℕ,
      ‖seq N - seq M‖ ^ 2 = ∫ ω, ‖cesaroFn X f N ω - cesaroFn X f M ω‖ ^ 2 ∂μ := by
    intro N M
    have h1 : ‖seq N - seq M‖ ^ 2 = (inner ℂ (seq N - seq M) (seq N - seq M)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, L2.inner_def]
    have hae : (fun ω => inner ℂ ((seq N - seq M) ω) ((seq N - seq M) ω)) =ᵐ[μ]
        fun ω => ((‖cesaroFn X f N ω - cesaroFn X f M ω‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [Lp.coeFn_sub (seq N) (seq M), (hmem N).coeFn_toLp, (hmem M).coeFn_toLp]
        with ω hsub hN hM
      rw [hsub, Pi.sub_apply, hN, hM, inner_self_eq_norm_sq_to_K]
      simp
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B ^ 2 / ε ^ 2)
    refine ⟨N₀, fun N hN M hM => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖seq N - seq M‖ ^ 2 ≤ 2 * B ^ 2 / (((min N M : ℕ) : ℝ) + 1) := by
      rw [hdist_sq N M]
      rcases le_total N M with h | h
      · rw [min_eq_left h]
        exact integral_norm_sq_cesaroFn_sub_le hX hexch hf hB_nonneg hf_B h
      · rw [min_eq_right h]
        have : (fun ω => ‖cesaroFn X f N ω - cesaroFn X f M ω‖ ^ 2) =
            fun ω => ‖cesaroFn X f M ω - cesaroFn X f N ω‖ ^ 2 := by
          ext ω; rw [norm_sub_rev]
        rw [this]
        exact integral_norm_sq_cesaroFn_sub_le hX hexch hf hB_nonneg hf_B h
    have hmin_ge : (N₀ : ℝ) ≤ ((min N M : ℕ) : ℝ) := by exact_mod_cast le_min hN hM
    have hlt_sq : ‖seq N - seq M‖ ^ 2 < ε ^ 2 := by
      calc ‖seq N - seq M‖ ^ 2
          ≤ 2 * B ^ 2 / (((min N M : ℕ) : ℝ) + 1) := hle
        _ < ε ^ 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 2 * B ^ 2 < ε ^ 2 * (N₀ : ℝ) := by
              have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN₀
              linarith
            nlinarith [sq_pos_of_pos hε]
    nlinarith [norm_nonneg (seq N - seq M)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  let g₀ : Ω → ℂ := (Lp.aestronglyMeasurable L).mk L
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable L).stronglyMeasurable_mk.measurable
  have hg₀_ae : (L : Ω → ℂ) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable L).ae_eq_mk
  have hg₀_L2 : MemLp g₀ 2 μ := (Lp.memLp L).ae_eq hg₀_ae
  have htend_g₀ : Tendsto (fun N => ∫ ω, ‖cesaroFn X f N ω - g₀ ω‖ ∂μ) atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ, ∫ ω, ‖cesaroFn X f N ω - g₀ ω‖ ∂μ ≤ ‖seq N - L‖ := by
      intro N
      have hsq : ∫ ω, ‖cesaroFn X f N ω - g₀ ω‖ ^ 2 ∂μ = ‖seq N - L‖ ^ 2 := by
        have h1 : ‖seq N - L‖ ^ 2 = (inner ℂ (seq N - L) (seq N - L)).re := by
          rw [inner_self_eq_norm_sq_to_K]
          simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h1, L2.inner_def]
        have hae : (fun ω => inner ℂ ((seq N - L) ω) ((seq N - L) ω)) =ᵐ[μ]
            fun ω => ((‖cesaroFn X f N ω - g₀ ω‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [Lp.coeFn_sub (seq N) L, (hmem N).coeFn_toLp, hg₀_ae]
            with ω hsub hN hLω
          rw [hsub, Pi.sub_apply, hN, hLω, inner_self_eq_norm_sq_to_K]
          simp
        rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]
      calc ∫ ω, ‖cesaroFn X f N ω - g₀ ω‖ ∂μ
          ≤ Real.sqrt (∫ ω, ‖cesaroFn X f N ω - g₀ ω‖ ^ 2 ∂μ) :=
            integral_norm_le_sqrt_integral_norm_sq ((hmem N).sub hg₀_L2)
        _ = ‖seq N - L‖ := by rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    refine squeeze_zero (fun N => integral_nonneg fun _ => norm_nonneg _) hbound ?_
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hL
  have hg₀_bdd_ae : ∀ᵐ ω ∂μ, ‖g₀ ω‖ ≤ B := by
    have hint_ex : Integrable (fun ω => max 0 (‖g₀ ω‖ - B)) μ := by
      have hg₀_int : Integrable (fun ω => ‖g₀ ω‖) μ :=
        memLp_one_iff_integrable.mp (hg₀_L2.mono_exponent one_le_two).norm
      exact (integrable_const 0).sup (hg₀_int.sub (integrable_const B))
    have hzero : ∫ ω, max 0 (‖g₀ ω‖ - B) ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => le_max_left _ _)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_g₀ (Eventually.of_forall fun N => ?_)
      have hdiff_int : Integrable (fun ω => ‖cesaroFn X f N ω - g₀ ω‖) μ :=
        memLp_one_iff_integrable.mp (((hmem N).sub hg₀_L2).mono_exponent one_le_two).norm
      refine integral_mono hint_ex hdiff_int fun ω => ?_
      refine max_le (norm_nonneg _) ?_
      have h1 : ‖g₀ ω‖ ≤ ‖cesaroFn X f N ω‖ + ‖cesaroFn X f N ω - g₀ ω‖ := by
        calc ‖g₀ ω‖ = ‖cesaroFn X f N ω - (cesaroFn X f N ω - g₀ ω)‖ := by ring_nf
          _ ≤ ‖cesaroFn X f N ω‖ + ‖cesaroFn X f N ω - g₀ ω‖ := norm_sub_le _ _
      linarith [norm_cesaroFn_le (X := X) hB_nonneg hf_B N ω]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left _ _) hint_ex).mp hzero
    filter_upwards [hae0] with ω hω
    have h1 : ‖g₀ ω‖ - B ≤ 0 := (le_max_right 0 (‖g₀ ω‖ - B)).trans_eq hω
    linarith
  let g : Ω → ℂ := fun ω => if ‖g₀ ω‖ ≤ B then g₀ ω else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le hg₀_meas.norm measurable_const) hg₀_meas measurable_const
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ B := by
    intro ω
    dsimp only [g]
    split_ifs with h
    · exact h
    · simpa using hB_nonneg
  have hg_ae : g =ᵐ[μ] g₀ := by
    filter_upwards [hg₀_bdd_ae] with ω hω
    simp [g, hω]
  refine ⟨g, hg_meas, hg_bdd, ?_⟩
  refine htend_g₀.congr fun N => ?_
  refine integral_congr_ae ?_
  filter_upwards [hg_ae] with ω hω
  rw [hω]

private noncomputable def cesaroLim (X : ℕ → Ω → ℝ) (μ : Measure Ω) (f : ℝ → ℂ) : Ω → ℂ :=
  open Classical in
  if h : ∃ g : Ω → ℂ, Measurable g ∧ (∀ ω, ‖g ω‖ ≤ sSup (Set.range fun x => ‖f x‖)) ∧
      Tendsto (fun N => ∫ ω, ‖cesaroFn X f N ω - g ω‖ ∂μ) atTop (𝓝 0)
  then h.choose
  else 0

private lemma cesaroLim_spec
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    Measurable (cesaroLim X μ f) ∧
      (∀ ω, ‖cesaroLim X μ f ω‖ ≤ C) ∧
      Tendsto (fun N => ∫ ω, ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ ∂μ) atTop (𝓝 0) := by
  have hex := exists_cesaroLim hX hexch hf hC hf_bdd
  have hdef : cesaroLim X μ f = hex.choose := by
    unfold cesaroLim
    rw [dif_pos hex]
  obtain ⟨hm, hb, ht⟩ := hex.choose_spec
  rw [hdef]
  have hB_le : sSup (Set.range fun x => ‖f x‖) ≤ C :=
    csSup_le ⟨‖f 0‖, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hf_bdd x)
  exact ⟨hm, fun ω => (hb ω).trans hB_le, ht⟩

private lemma cesaroLim_unique
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C)
    {g : Ω → ℂ} (hg_int : Integrable g μ)
    (ht : Tendsto (fun N => ∫ ω, ‖cesaroFn X f N ω - g ω‖ ∂μ) atTop (𝓝 0)) :
    cesaroLim X μ f =ᵐ[μ] g := by
  obtain ⟨hm, hb, htL⟩ := cesaroLim_spec hX hexch hf hC hf_bdd
  have hL_int : Integrable (cesaroLim X μ f) μ :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have hzero : ∫ ω, ‖cesaroLim X μ f ω - g ω‖ ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => norm_nonneg _)
    have hsum : Tendsto (fun N => (∫ ω, ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ ∂μ) +
        (∫ ω, ‖cesaroFn X f N ω - g ω‖ ∂μ)) atTop (𝓝 0) := by
      simpa using htL.add ht
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall fun N => ?_)
    dsimp only
    have hN_int : Integrable (cesaroFn X f N) μ :=
      Integrable.of_bound (measurable_cesaroFn hX hf N).aestronglyMeasurable C
        (ae_of_all _ (norm_cesaroFn_le hC hf_bdd N))
    have hNL : Integrable (fun ω => ‖cesaroFn X f N ω - cesaroLim X μ f ω‖) μ :=
      (hN_int.sub hL_int).norm
    have hNg : Integrable (fun ω => ‖cesaroFn X f N ω - g ω‖) μ :=
      (hN_int.sub hg_int).norm
    rw [← integral_add hNL hNg]
    refine integral_mono (hL_int.sub hg_int).norm (hNL.add hNg) fun ω => ?_
    calc ‖cesaroLim X μ f ω - g ω‖
        = ‖(cesaroFn X f N ω - g ω) - (cesaroFn X f N ω - cesaroLim X μ f ω)‖ := by ring_nf
      _ ≤ ‖cesaroFn X f N ω - g ω‖ + ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ := norm_sub_le _ _
      _ = ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ + ‖cesaroFn X f N ω - g ω‖ := add_comm _ _
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hL_int.sub hg_int).norm).mp hzero
  filter_upwards [hae0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp hω)

private lemma cesaroLim_const
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (c : ℂ) :
    cesaroLim X μ (fun _ => c) =ᵐ[μ] fun _ => c := by
  refine cesaroLim_unique hX hexch measurable_const (norm_nonneg c) (fun _ => le_rfl)
    (integrable_const c) ?_
  have hconst : ∀ N ω, cesaroFn X (fun _ => c) N ω = c := by
    intro N ω
    simp only [cesaroFn, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < N + 1).ne'
    push_cast
    field_simp
  simp [hconst]

private lemma cesaroLim_add
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f₁ f₂ : ℝ → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {C : ℝ} (hC : 0 ≤ C) (hb₁ : ∀ x, ‖f₁ x‖ ≤ C) (hb₂ : ∀ x, ‖f₂ x‖ ≤ C) :
    cesaroLim X μ (fun x => f₁ x + f₂ x) =ᵐ[μ] fun ω => cesaroLim X μ f₁ ω + cesaroLim X μ f₂ ω := by
  obtain ⟨hm₁, hbd₁, ht₁⟩ := cesaroLim_spec hX hexch hf₁ hC hb₁
  obtain ⟨hm₂, hbd₂, ht₂⟩ := cesaroLim_spec hX hexch hf₂ hC hb₂
  have hint₁ : Integrable (cesaroLim X μ f₁) μ :=
    Integrable.of_bound hm₁.aestronglyMeasurable C (ae_of_all _ hbd₁)
  have hint₂ : Integrable (cesaroLim X μ f₂) μ :=
    Integrable.of_bound hm₂.aestronglyMeasurable C (ae_of_all _ hbd₂)
  refine cesaroLim_unique (f := fun x => f₁ x + f₂ x) (C := C + C) hX hexch (hf₁.add hf₂)
    (by positivity) (fun x => (norm_add_le _ _).trans (by linarith [hb₁ x, hb₂ x]))
    (hint₁.add hint₂) ?_
  refine squeeze_zero (fun N => integral_nonneg fun _ => norm_nonneg _) (fun N => ?_)
    (by simpa using ht₁.add ht₂)
  have hN₁ : Integrable (cesaroFn X f₁ N) μ :=
    Integrable.of_bound (measurable_cesaroFn hX hf₁ N).aestronglyMeasurable C
      (ae_of_all _ (norm_cesaroFn_le hC hb₁ N))
  have hN₂ : Integrable (cesaroFn X f₂ N) μ :=
    Integrable.of_bound (measurable_cesaroFn hX hf₂ N).aestronglyMeasurable C
      (ae_of_all _ (norm_cesaroFn_le hC hb₂ N))
  have hd₁ : Integrable (fun ω => ‖cesaroFn X f₁ N ω - cesaroLim X μ f₁ ω‖) μ :=
    (hN₁.sub hint₁).norm
  have hd₂ : Integrable (fun ω => ‖cesaroFn X f₂ N ω - cesaroLim X μ f₂ ω‖) μ :=
    (hN₂.sub hint₂).norm
  have hNsum : Integrable (cesaroFn X (fun x => f₁ x + f₂ x) N) μ :=
    Integrable.of_bound (measurable_cesaroFn hX (hf₁.add hf₂) N).aestronglyMeasurable (C + C)
      (ae_of_all _ (norm_cesaroFn_le (by positivity)
        (fun x => (norm_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])) N))
  rw [← integral_add hd₁ hd₂]
  refine integral_mono (hNsum.sub (hint₁.add hint₂)).norm (hd₁.add hd₂) fun ω => ?_
  have hfn : cesaroFn X (fun x => f₁ x + f₂ x) N ω = cesaroFn X f₁ N ω + cesaroFn X f₂ N ω := by
    simp only [cesaroFn, Finset.sum_add_distrib, mul_add]
  rw [hfn]
  calc ‖cesaroFn X f₁ N ω + cesaroFn X f₂ N ω - (cesaroLim X μ f₁ ω + cesaroLim X μ f₂ ω)‖
      = ‖(cesaroFn X f₁ N ω - cesaroLim X μ f₁ ω) + (cesaroFn X f₂ N ω - cesaroLim X μ f₂ ω)‖ := by
        ring_nf
    _ ≤ ‖cesaroFn X f₁ N ω - cesaroLim X μ f₁ ω‖ + ‖cesaroFn X f₂ N ω - cesaroLim X μ f₂ ω‖ :=
        norm_add_le _ _

private lemma cesaroLim_const_mul
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (c : ℂ) {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    cesaroLim X μ (fun x => c * f x) =ᵐ[μ] fun ω => c * cesaroLim X μ f ω := by
  obtain ⟨hm, hbd, ht⟩ := cesaroLim_spec hX hexch hf hC hb
  have hint : Integrable (cesaroLim X μ f) μ :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hbd)
  refine cesaroLim_unique (f := fun x => c * f x) (C := ‖c‖ * C) hX hexch
    (measurable_const.mul hf) (by positivity)
    (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg c))
    (hint.const_mul c) ?_
  have heq : ∀ N, ∫ ω, ‖cesaroFn X (fun x => c * f x) N ω - c * cesaroLim X μ f ω‖ ∂μ =
      ‖c‖ * ∫ ω, ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ ∂μ := by
    intro N
    rw [← integral_const_mul]
    congr 1 with ω
    have hfn : cesaroFn X (fun x => c * f x) N ω = c * cesaroFn X f N ω := by
      simp only [cesaroFn, ← Finset.mul_sum]
      ring
    rw [hfn, ← mul_sub, norm_mul]
  simp_rw [heq]
  simpa using ht.const_mul ‖c‖

private lemma cesaroLim_conj
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    cesaroLim X μ (fun x => starRingEnd ℂ (f x)) =ᵐ[μ] fun ω => starRingEnd ℂ (cesaroLim X μ f ω) := by
  obtain ⟨hm, hbd, ht⟩ := cesaroLim_spec hX hexch hf hC hb
  have hint : Integrable (fun ω => starRingEnd ℂ (cesaroLim X μ f ω)) μ :=
    Integrable.of_bound (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Complex.norm_conj]; exact hbd ω)
  refine cesaroLim_unique (f := fun x => starRingEnd ℂ (f x)) (C := C) hX hexch
    (Complex.continuous_conj.measurable.comp hf) hC
    (fun x => by rw [Complex.norm_conj]; exact hb x) hint ?_
  have heq : ∀ N, ∫ ω, ‖cesaroFn X (fun x => starRingEnd ℂ (f x)) N ω -
        starRingEnd ℂ (cesaroLim X μ f ω)‖ ∂μ =
      ∫ ω, ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ ∂μ := by
    intro N
    congr 1 with ω
    have hfn : cesaroFn X (fun x => starRingEnd ℂ (f x)) N ω =
        starRingEnd ℂ (cesaroFn X f N ω) := by
      simp [cesaroFn, map_mul, map_sum]
    rw [hfn, ← map_sub, Complex.norm_conj]
  simp_rw [heq]
  exact ht

private lemma cesaroLim_finset_sum
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Measurable (f i))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ C) :
    cesaroLim X μ (fun x => ∑ i ∈ s, f i x) =ᵐ[μ] fun ω => ∑ i ∈ s, cesaroLim X μ (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using cesaroLim_const hX hexch (0 : ℂ)
  | @insert a t hat ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hb_a : ∀ x, ‖f a x‖ ≤ C := hb a (Finset.mem_insert_self a t)
    have hb_t : ∀ i ∈ t, ∀ x, ‖f i x‖ ≤ C := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsum_meas : Measurable (fun x => ∑ i ∈ t, f i x) :=
      Finset.measurable_sum t fun i hi => hf_t i hi
    have hsum_bdd : ∀ x, ‖∑ i ∈ t, f i x‖ ≤ (t.card : ℝ) * C := fun x =>
      (norm_sum_le _ _).trans (by
        calc ∑ i ∈ t, ‖f i x‖ ≤ ∑ _i ∈ t, C := Finset.sum_le_sum fun i hi => hb_t i hi x
          _ = (t.card : ℝ) * C := by simp)
    set M : ℝ := max C ((t.card : ℝ) * C)
    have hM : 0 ≤ M := le_trans hC (le_max_left _ _)
    have hadd := cesaroLim_add hX hexch hf_a hsum_meas hM
      (fun x => (hb_a x).trans (le_max_left _ _))
      (fun x => (hsum_bdd x).trans (le_max_right _ _))
    have hsum_eq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hsum_eq]
    filter_upwards [hadd, ih hf_t hb_t] with ω hω1 hω2
    rw [hω1, hω2, Finset.sum_insert hat]

private lemma cesaroLim_real_im_zero
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    (fun ω => (cesaroLim X μ (fun x => (f x : ℂ)) ω).im) =ᵐ[μ] 0 := by
  have hfc : Measurable (fun x => (f x : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hbc : ∀ x, ‖(f x : ℂ)‖ ≤ C := fun x => by simpa [Complex.norm_real] using hb x
  have hconj := cesaroLim_conj hX hexch hfc hC hbc
  have heq : (fun x => starRingEnd ℂ (f x : ℂ)) = fun x => (f x : ℂ) := by
    ext x; simp
  rw [heq] at hconj
  filter_upwards [hconj] with ω hω
  have him := congrArg Complex.im hω
  simp only [Complex.conj_im] at him
  simp only [Pi.zero_apply]
  linarith

private lemma cesaroLim_real_nonneg
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hnonneg : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C) :
    ∀ᵐ ω ∂μ, 0 ≤ (cesaroLim X μ (fun x => (f x : ℂ)) ω).re := by
  have hfc : Measurable (fun x => (f x : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hbc : ∀ x, ‖(f x : ℂ)‖ ≤ C := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hnonneg x)]; exact hb x
  obtain ⟨hm, hbd, ht⟩ := cesaroLim_spec hX hexch hfc hC hbc
  have hint_neg : Integrable (fun ω => max 0 (-(cesaroLim X μ (fun x => (f x : ℂ)) ω).re)) μ := by
    refine Integrable.of_bound
      (measurable_const.max (Complex.continuous_re.measurable.comp hm).neg).aestronglyMeasurable
      C (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hC (by linarith [neg_abs_le (cesaroLim X μ (fun x => (f x : ℂ)) ω).re,
      (Complex.abs_re_le_norm (cesaroLim X μ (fun x => (f x : ℂ)) ω)).trans (hbd ω)])
  have hzero : ∫ ω, max 0 (-(cesaroLim X μ (fun x => (f x : ℂ)) ω).re) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => le_max_left _ _)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun N => ?_)
    have hN_int : Integrable (fun ω => ‖cesaroFn X (fun x => (f x : ℂ)) N ω -
        cesaroLim X μ (fun x => (f x : ℂ)) ω‖) μ := by
      refine Integrable.of_bound
        ((measurable_cesaroFn hX hfc N).sub hm).norm.aestronglyMeasurable (C + C)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (norm_cesaroFn_le hC hbc N ω) (hbd ω))
    refine integral_mono hint_neg hN_int fun ω => ?_
    refine max_le (norm_nonneg _) ?_
    have hAn_nonneg : 0 ≤ (cesaroFn X (fun x => (f x : ℂ)) N ω).re := by
      simp only [cesaroFn, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hnonneg (X j ω))
    have hre_le : (cesaroFn X (fun x => (f x : ℂ)) N ω -
        cesaroLim X μ (fun x => (f x : ℂ)) ω).re ≤
        ‖cesaroFn X (fun x => (f x : ℂ)) N ω - cesaroLim X μ (fun x => (f x : ℂ)) ω‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    simp only [sub_re] at hre_le
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left _ _) hint_neg).mp hzero
  filter_upwards [hae0] with ω hω
  have h1 : -(cesaroLim X μ (fun x => (f x : ℂ)) ω).re ≤ 0 :=
    (le_max_right 0 _).trans_eq hω
  linarith

private lemma cesaroLim_norm_le_real
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ x, ‖f x‖ ≤ g x) (hg_bdd : ∀ x, g x ≤ C) :
    ∀ᵐ ω ∂μ, ‖cesaroLim X μ f ω‖ ≤ (cesaroLim X μ (fun x => (g x : ℂ)) ω).re := by
  have hgc : Measurable (fun x => (g x : ℂ)) := Complex.continuous_ofReal.measurable.comp hg
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => le_trans (norm_nonneg _) (hfg x)
  have hf_bdd : ∀ x, ‖f x‖ ≤ C := fun x => (hfg x).trans (hg_bdd x)
  have hgc_bdd : ∀ x, ‖(g x : ℂ)‖ ≤ C := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hg_nonneg x)]; exact hg_bdd x
  obtain ⟨hmf, hbdf, htf⟩ := cesaroLim_spec hX hexch hf hC hf_bdd
  obtain ⟨hmg, hbdg, htg⟩ := cesaroLim_spec hX hexch hgc hC hgc_bdd
  have hint_ex : Integrable (fun ω => max 0 (‖cesaroLim X μ f ω‖ -
      (cesaroLim X μ (fun x => (g x : ℂ)) ω).re)) μ := by
    refine Integrable.of_bound
      (measurable_const.max (hmf.norm.sub (Complex.continuous_re.measurable.comp hmg))).aestronglyMeasurable
      (C + C) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) (by
      have h1 := hbdf ω
      have h2 := (Complex.abs_re_le_norm (cesaroLim X μ (fun x => (g x : ℂ)) ω)).trans (hbdg ω)
      linarith [neg_abs_le (cesaroLim X μ (fun x => (g x : ℂ)) ω).re])
  have hzero : ∫ ω, max 0 (‖cesaroLim X μ f ω‖ - (cesaroLim X μ (fun x => (g x : ℂ)) ω).re) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => le_max_left _ _)
    have hsum : Tendsto (fun N => (∫ ω, ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ ∂μ) +
        (∫ ω, ‖cesaroFn X (fun x => (g x : ℂ)) N ω - cesaroLim X μ (fun x => (g x : ℂ)) ω‖ ∂μ))
        atTop (𝓝 0) := by
      simpa using htf.add htg
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall fun N => ?_)
    dsimp only
    have hNf : Integrable (fun ω => ‖cesaroFn X f N ω - cesaroLim X μ f ω‖) μ :=
      Integrable.of_bound ((measurable_cesaroFn hX hf N).sub hmf).norm.aestronglyMeasurable (C + C)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (norm_cesaroFn_le hC hf_bdd N ω) (hbdf ω)))
    have hNg : Integrable (fun ω => ‖cesaroFn X (fun x => (g x : ℂ)) N ω -
        cesaroLim X μ (fun x => (g x : ℂ)) ω‖) μ :=
      Integrable.of_bound ((measurable_cesaroFn hX hgc N).sub hmg).norm.aestronglyMeasurable (C + C)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (norm_cesaroFn_le hC hgc_bdd N ω) (hbdg ω)))
    rw [← integral_add hNf hNg]
    refine integral_mono hint_ex (hNf.add hNg) fun ω => ?_
    refine max_le (by positivity) ?_
    have hA_le : ‖cesaroFn X f N ω‖ ≤ (cesaroFn X (fun x => (g x : ℂ)) N ω).re := by
      simp only [cesaroFn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹),
        mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      exact Finset.sum_le_sum fun j _ => hfg (X j ω)
    have h1 : ‖cesaroLim X μ f ω‖ - ‖cesaroFn X f N ω‖ ≤
        ‖cesaroFn X f N ω - cesaroLim X μ f ω‖ := by
      have := norm_sub_norm_le (cesaroLim X μ f ω) (cesaroFn X f N ω)
      rw [norm_sub_rev] at this
      exact this
    have h2 : (cesaroFn X (fun x => (g x : ℂ)) N ω).re -
        (cesaroLim X μ (fun x => (g x : ℂ)) ω).re ≤
        ‖cesaroFn X (fun x => (g x : ℂ)) N ω - cesaroLim X μ (fun x => (g x : ℂ)) ω‖ := by
      have := (le_abs_self _).trans
        (Complex.abs_re_le_norm (cesaroFn X (fun x => (g x : ℂ)) N ω -
          cesaroLim X μ (fun x => (g x : ℂ)) ω))
      simpa [sub_re] using this
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left _ _) hint_ex).mp hzero
  filter_upwards [hae0] with ω hω
  have h1 : ‖cesaroLim X μ f ω‖ - (cesaroLim X μ (fun x => (g x : ℂ)) ω).re ≤ 0 :=
    (le_max_right 0 _).trans_eq hω
  linarith

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    {D : ℝ} (hD : 1 ≤ D) (ha : ∀ i ∈ s, ‖a i‖ ≤ D) (hb : ∀ i ∈ s, ‖b i‖ ≤ D) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ D ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.prod_insert hxt, Finset.card_insert_of_notMem hxt,
      Finset.sum_insert hxt]
    have hD0 : 0 ≤ D := le_trans zero_le_one hD
    have hprod_a : ‖∏ i ∈ t, a i‖ ≤ D ^ t.card := by
      calc ‖∏ i ∈ t, a i‖ = ∏ i ∈ t, ‖a i‖ := norm_prod _ _
        _ ≤ ∏ _i ∈ t, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        _ = D ^ t.card := by simp
    have hbx : ‖b x‖ ≤ D := hb x (Finset.mem_insert_self x t)
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hpow : D ^ t.card ≤ D ^ (t.card + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hD0 _) hD
    calc ‖a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i‖
        = ‖(a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := by ring_nf
      _ ≤ ‖(a x - b x) * ∏ i ∈ t, a i‖ + ‖b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ t, a i‖ + ‖b x‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * D ^ t.card + D * (D ^ t.card * ∑ i ∈ t, ‖a i - b i‖) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hprod_a (norm_nonneg _))
            (mul_le_mul hbx hih (norm_nonneg _) hD0)
      _ ≤ ‖a x - b x‖ * D ^ (t.card + 1) + D ^ (t.card + 1) * ∑ i ∈ t, ‖a i - b i‖ := by
          have h1 : ‖a x - b x‖ * D ^ t.card ≤ ‖a x - b x‖ * D ^ (t.card + 1) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg (a x - b x))
          have h2 : D * (D ^ t.card * ∑ i ∈ t, ‖a i - b i‖) =
              D ^ (t.card + 1) * ∑ i ∈ t, ‖a i - b i‖ := by
            rw [pow_succ]; ring
          linarith
      _ = D ^ (t.card + 1) * (‖a x - b x‖ + ∑ i ∈ t, ‖a i - b i‖) := by ring

private lemma card_bad_tuples_le (k m N : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun t : Fin k → Fin (N + 1) =>
      ¬ (Function.Injective t ∧ ∀ r, m ≤ (t r).val))).card : ℕ) ≤
      (k * m + k * k) * (N + 1) ^ (k - 1) := by
  classical
  let sliceCard : ∀ (r₀ : Fin k) (S : Finset (Fin k → Fin (N + 1))),
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, (∀ r : Fin k, r ≠ r₀ → t₁ r = t₂ r) → t₁ = t₂) →
      S.card ≤ (N + 1) ^ (k - 1) := by
    intro r₀ S huniq
    let proj : (Fin k → Fin (N + 1)) → ({r : Fin k // r ≠ r₀} → Fin (N + 1)) :=
      fun t r => t r.val
    have hinj : Set.InjOn proj S := by
      intro t₁ ht₁ t₂ ht₂ heq
      refine huniq t₁ ht₁ t₂ ht₂ fun r hr => ?_
      exact congr_fun heq ⟨r, hr⟩
    calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({r : Fin k // r ≠ r₀} → Fin (N + 1)) := Finset.card_le_univ _
      _ = (N + 1) ^ (k - 1) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have hsub : Fintype.card {r : Fin k // r ≠ r₀} = k - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          rw [hsub]
  set Bad : Finset (Fin k → Fin (N + 1)) :=
    Finset.univ.filter (fun t => ¬ (Function.Injective t ∧ ∀ r, m ≤ (t r).val))
  set B₁ : Finset (Fin k → Fin (N + 1)) :=
    Finset.univ.biUnion fun r : Fin k =>
      (Finset.range m).biUnion fun a : ℕ =>
        Finset.univ.filter fun t : Fin k → Fin (N + 1) => (t r).val = a
  set B₂ : Finset (Fin k → Fin (N + 1)) :=
    Finset.univ.biUnion fun r₁ : Fin k =>
      (Finset.univ.erase r₁).biUnion fun r₂ : Fin k =>
        Finset.univ.filter fun t : Fin k → Fin (N + 1) => t r₁ = t r₂
  have hsub : Bad ⊆ B₁ ∪ B₂ := by
    intro t ht
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall,
      not_le] at ht
    rw [Finset.mem_union]
    rcases ht with hnotinj | ⟨r, hr⟩
    · right
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
      simp only [B₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_filter]
      exact ⟨r₁, r₂, ⟨Ne.symm hne, trivial⟩, heq⟩
    · left
      simp only [B₁, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_filter]
      exact ⟨r, (t r).val, hr, rfl⟩
  have hB₁ : B₁.card ≤ k * m * (N + 1) ^ (k - 1) := by
    calc B₁.card
        ≤ ∑ r : Fin k, ((Finset.range m).biUnion fun a : ℕ =>
            Finset.univ.filter fun t : Fin k → Fin (N + 1) => (t r).val = a).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r : Fin k, ∑ a ∈ Finset.range m,
            (Finset.univ.filter fun t : Fin k → Fin (N + 1) => (t r).val = a).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, ∑ _a ∈ Finset.range m, (N + 1) ^ (k - 1) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => ?_
          refine sliceCard r _ fun t₁ ht₁ t₂ ht₂ hrest => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          funext i
          by_cases hi : i = r
          · subst hi; exact Fin.ext (ht₁.trans ht₂.symm)
          · exact hrest i hi
      _ = k * m * (N + 1) ^ (k - 1) := by
          simp [mul_assoc]
  have hB₂ : B₂.card ≤ k * k * (N + 1) ^ (k - 1) := by
    calc B₂.card
        ≤ ∑ r₁ : Fin k, ((Finset.univ.erase r₁).biUnion fun r₂ : Fin k =>
            Finset.univ.filter fun t : Fin k → Fin (N + 1) => t r₁ = t r₂).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r₁ : Fin k, ∑ r₂ ∈ Finset.univ.erase r₁,
            (Finset.univ.filter fun t : Fin k → Fin (N + 1) => t r₁ = t r₂).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ r₁ : Fin k, ∑ _r₂ ∈ Finset.univ.erase r₁, (N + 1) ^ (k - 1) := by
          refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ hr₂ => ?_
          have hne : r₂ ≠ r₁ := Finset.ne_of_mem_erase hr₂
          refine sliceCard r₁ _ fun t₁ ht₁ t₂ ht₂ hrest => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          funext i
          by_cases hi : i = r₁
          · subst hi; rw [ht₁, ht₂, hrest r₂ hne]
          · exact hrest i hi
      _ ≤ ∑ _r₁ : Fin k, ∑ _r₂ : Fin k, (N + 1) ^ (k - 1) := by
          refine Finset.sum_le_sum fun r₁ _ => ?_
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset r₁ Finset.univ)
      _ = k * k * (N + 1) ^ (k - 1) := by
          simp [mul_assoc]
  have _ := hk
  calc Bad.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hsub
    _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
    _ ≤ k * m * (N + 1) ^ (k - 1) + k * k * (N + 1) ^ (k - 1) := Nat.add_le_add hB₁ hB₂
    _ = (k * m + k * k) * (N + 1) ^ (k - 1) := by ring

private theorem integral_prod_cesaroLim_mul_X
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {k m : ℕ}
    (f : Fin k → ℝ → ℂ) (hf_meas : ∀ r, Measurable (f r))
    (g : Fin m → ℝ → ℂ) (hg_meas : ∀ s, Measurable (g s))
    {C : ℝ} (_hC : 0 ≤ C) (hf_bdd : ∀ r x, ‖f r x‖ ≤ C) (hg_bdd : ∀ s x, ‖g s x‖ ≤ C) :
    ∫ ω, (∏ r : Fin k, cesaroLim X μ (f r) ω) * (∏ s : Fin m, g s (X s ω)) ∂μ =
      ∫ ω, (∏ r : Fin k, f r (X (m + r) ω)) * (∏ s : Fin m, g s (X s ω)) ∂μ := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set D : ℝ := max C 1
  have hD1 : 1 ≤ D := le_max_right C 1
  have hD0 : 0 ≤ D := le_trans zero_le_one hD1
  have hfD : ∀ r x, ‖f r x‖ ≤ D := fun r x => (hf_bdd r x).trans (le_max_left C 1)
  have hgD : ∀ s x, ‖g s x‖ ≤ D := fun s x => (hg_bdd s x).trans (le_max_left C 1)
  set LHS : ℂ := ∫ ω, (∏ r : Fin k, cesaroLim X μ (f r) ω) * (∏ s : Fin m, g s (X s ω)) ∂μ
  set RHS : ℂ := ∫ ω, (∏ r : Fin k, f r (X (m + r) ω)) * (∏ s : Fin m, g s (X s ω)) ∂μ
  set Iseq : ℕ → ℂ := fun N =>
    ∫ ω, (∏ r : Fin k, cesaroFn X (f r) N ω) * (∏ s : Fin m, g s (X s ω)) ∂μ
  have hg_prod_meas : Measurable (fun ω => ∏ s : Fin m, g s (X s ω)) :=
    Finset.measurable_prod _ fun s _ => (hg_meas s).comp (hX s)
  have hg_prod_bdd : ∀ ω, ‖∏ s : Fin m, g s (X s ω)‖ ≤ D ^ m := fun ω => by
    calc ‖∏ s : Fin m, g s (X s ω)‖ = ∏ s : Fin m, ‖g s (X s ω)‖ := norm_prod _ _
      _ ≤ ∏ _s : Fin m, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun s _ => hgD s _)
      _ = D ^ m := by simp
  have hspec : ∀ r : Fin k,
      Measurable (cesaroLim X μ (f r)) ∧
      (∀ ω, ‖cesaroLim X μ (f r) ω‖ ≤ D) ∧
      Tendsto (fun N => ∫ ω, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖ ∂μ) atTop (𝓝 0) :=
    fun r => cesaroLim_spec hX hexch (hf_meas r) hD0 (hfD r)
  -- Step 1: Iseq N → LHS
  have htend_LHS : Tendsto Iseq atTop (𝓝 LHS) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_zero : Tendsto (fun N => (D ^ k * D ^ m) *
        ∑ r : Fin k, ∫ ω, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖ ∂μ) atTop (𝓝 0) := by
      have hs : Tendsto (fun N => ∑ r : Fin k,
          ∫ ω, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖ ∂μ) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun r _ => (hspec r).2.2
      simpa using hs.const_mul (D ^ k * D ^ m)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsum_zero
    have hint_A : Integrable (fun ω => (∏ r : Fin k, cesaroFn X (f r) N ω) *
        (∏ s : Fin m, g s (X s ω))) μ := by
      refine Integrable.of_bound
        ((Finset.measurable_prod _ fun r _ => measurable_cesaroFn hX (hf_meas r) N).mul
          hg_prod_meas).aestronglyMeasurable (D ^ k * D ^ m) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      refine mul_le_mul ?_ (hg_prod_bdd ω) (norm_nonneg _) (pow_nonneg hD0 k)
      calc ‖∏ r : Fin k, cesaroFn X (f r) N ω‖ = ∏ r : Fin k, ‖cesaroFn X (f r) N ω‖ := norm_prod _ _
        _ ≤ ∏ _r : Fin k, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun r _ => norm_cesaroFn_le hD0 (hfD r) N ω)
        _ = D ^ k := by simp
    have hint_L : Integrable (fun ω => (∏ r : Fin k, cesaroLim X μ (f r) ω) *
        (∏ s : Fin m, g s (X s ω))) μ := by
      refine Integrable.of_bound
        ((Finset.measurable_prod _ fun r _ => (hspec r).1).mul hg_prod_meas).aestronglyMeasurable
        (D ^ k * D ^ m) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      refine mul_le_mul ?_ (hg_prod_bdd ω) (norm_nonneg _) (pow_nonneg hD0 k)
      calc ‖∏ r : Fin k, cesaroLim X μ (f r) ω‖ = ∏ r : Fin k, ‖cesaroLim X μ (f r) ω‖ := norm_prod _ _
        _ ≤ ∏ _r : Fin k, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun r _ => (hspec r).2.1 ω)
        _ = D ^ k := by simp
    have hint_diff : ∀ r : Fin k,
        Integrable (fun ω => ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖) μ := fun r =>
      Integrable.of_bound
        ((measurable_cesaroFn hX (hf_meas r) N).sub (hspec r).1).norm.aestronglyMeasurable
        (D + D) (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans
            (add_le_add (norm_cesaroFn_le hD0 (hfD r) N ω) ((hspec r).2.1 ω)))
    calc ‖Iseq N - LHS‖
        = ‖∫ ω, ((∏ r : Fin k, cesaroFn X (f r) N ω) - ∏ r : Fin k, cesaroLim X μ (f r) ω) *
            (∏ s : Fin m, g s (X s ω)) ∂μ‖ := by
          rw [← integral_sub hint_A hint_L]
          congr 1; congr 1 with ω; ring
      _ ≤ ∫ ω, ‖((∏ r : Fin k, cesaroFn X (f r) N ω) - ∏ r : Fin k, cesaroLim X μ (f r) ω) *
            (∏ s : Fin m, g s (X s ω))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (D ^ k * D ^ m) *
            ∑ r : Fin k, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖ ∂μ := by
          refine integral_mono
            (hint_A.sub hint_L |>.congr (ae_of_all _ fun ω => by dsimp only [Pi.sub_apply]; ring)).norm
            ((integrable_finsetSum _ fun r _ => hint_diff r).const_mul _) fun ω => ?_
          rw [norm_mul]
          have hprod := norm_prod_sub_prod_le Finset.univ
            (fun r : Fin k => cesaroFn X (f r) N ω) (fun r : Fin k => cesaroLim X μ (f r) ω)
            hD1 (fun r _ => norm_cesaroFn_le hD0 (hfD r) N ω) (fun r _ => (hspec r).2.1 ω)
          simp only [Finset.card_univ, Fintype.card_fin] at hprod
          calc ‖(∏ r : Fin k, cesaroFn X (f r) N ω) - ∏ r : Fin k, cesaroLim X μ (f r) ω‖ *
                ‖∏ s : Fin m, g s (X s ω)‖
              ≤ (D ^ k * ∑ r : Fin k, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖) *
                  D ^ m :=
                mul_le_mul hprod (hg_prod_bdd ω) (norm_nonneg _)
                  (mul_nonneg (pow_nonneg hD0 k) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
            _ = (D ^ k * D ^ m) *
                  ∑ r : Fin k, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖ := by ring
      _ = (D ^ k * D ^ m) * ∑ r : Fin k, ∫ ω, ‖cesaroFn X (f r) N ω - cesaroLim X μ (f r) ω‖ ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun r _ => hint_diff r]
  -- Step 2: Iseq N → RHS
  have htend_RHS : Tendsto Iseq atTop (𝓝 RHS) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun N : ℕ =>
        ((k * m + k * k : ℕ) : ℝ) * (2 * (D ^ k * D ^ m)) * ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hinv.const_mul (((k * m + k * k : ℕ) : ℝ) * (2 * (D ^ k * D ^ m)))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hzero
    let J : (Fin k → Fin (N + 1)) → ℂ := fun t =>
      ∫ ω, (∏ r : Fin k, f r (X (t r) ω)) * (∏ s : Fin m, g s (X s ω)) ∂μ
    have hJ_int : ∀ t : Fin k → Fin (N + 1),
        Integrable (fun ω => (∏ r : Fin k, f r (X (t r) ω)) * (∏ s : Fin m, g s (X s ω))) μ := by
      intro t
      refine Integrable.of_bound
        ((Finset.measurable_prod _ fun r _ => (hf_meas r).comp (hX (t r))).mul
          hg_prod_meas).aestronglyMeasurable (D ^ k * D ^ m) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      refine mul_le_mul ?_ (hg_prod_bdd ω) (norm_nonneg _) (pow_nonneg hD0 k)
      calc ‖∏ r : Fin k, f r (X (t r) ω)‖ = ∏ r : Fin k, ‖f r (X (t r) ω)‖ := norm_prod _ _
        _ ≤ ∏ _r : Fin k, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun r _ => hfD r _)
        _ = D ^ k := by simp
    have hJ_norm : ∀ t : Fin k → Fin (N + 1), ‖J t‖ ≤ D ^ k * D ^ m := by
      intro t
      calc ‖J t‖ ≤ ∫ ω, ‖(∏ r : Fin k, f r (X (t r) ω)) * (∏ s : Fin m, g s (X s ω))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, D ^ k * D ^ m ∂μ := by
            refine integral_mono (hJ_int t).norm (integrable_const _) fun ω => ?_
            rw [norm_mul]
            refine mul_le_mul ?_ (hg_prod_bdd ω) (norm_nonneg _) (pow_nonneg hD0 k)
            calc ‖∏ r : Fin k, f r (X (t r) ω)‖ = ∏ r : Fin k, ‖f r (X (t r) ω)‖ := norm_prod _ _
              _ ≤ ∏ _r : Fin k, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                  (fun r _ => hfD r _)
              _ = D ^ k := by simp
        _ = D ^ k * D ^ m := by simp
    have hRHS_norm : ‖RHS‖ ≤ D ^ k * D ^ m := by
      have hintR : Integrable (fun ω => (∏ r : Fin k, f r (X (m + r) ω)) *
          (∏ s : Fin m, g s (X s ω))) μ := by
        refine Integrable.of_bound
          ((Finset.measurable_prod _ fun r _ => (hf_meas r).comp (hX (m + r))).mul
            hg_prod_meas).aestronglyMeasurable (D ^ k * D ^ m) (ae_of_all _ fun ω => ?_)
        rw [norm_mul]
        refine mul_le_mul ?_ (hg_prod_bdd ω) (norm_nonneg _) (pow_nonneg hD0 k)
        calc ‖∏ r : Fin k, f r (X (m + r) ω)‖ = ∏ r : Fin k, ‖f r (X (m + r) ω)‖ := norm_prod _ _
          _ ≤ ∏ _r : Fin k, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
              (fun r _ => hfD r _)
          _ = D ^ k := by simp
      calc ‖RHS‖ ≤ ∫ ω, ‖(∏ r : Fin k, f r (X (m + r) ω)) * (∏ s : Fin m, g s (X s ω))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, D ^ k * D ^ m ∂μ := by
            refine integral_mono hintR.norm (integrable_const _) fun ω => ?_
            rw [norm_mul]
            refine mul_le_mul ?_ (hg_prod_bdd ω) (norm_nonneg _) (pow_nonneg hD0 k)
            calc ‖∏ r : Fin k, f r (X (m + r) ω)‖ = ∏ r : Fin k, ‖f r (X (m + r) ω)‖ := norm_prod _ _
              _ ≤ ∏ _r : Fin k, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                  (fun r _ => hfD r _)
              _ = D ^ k := by simp
        _ = D ^ k * D ^ m := by simp
    have hIseq_eq : Iseq N = Complex.ofReal ((((N : ℝ) + 1) ^ k)⁻¹) * ∑ t : Fin k → Fin (N + 1), J t := by
      have hexp : (fun ω => (∏ r : Fin k, cesaroFn X (f r) N ω) * (∏ s : Fin m, g s (X s ω))) =
          fun ω => Complex.ofReal ((((N : ℝ) + 1) ^ k)⁻¹) *
            ∑ t : Fin k → Fin (N + 1),
              (∏ r : Fin k, f r (X (t r) ω)) * (∏ s : Fin m, g s (X s ω)) := by
        ext ω
        simp only [cesaroFn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hsum_fin : ∀ r : Fin k,
            ∑ j ∈ Finset.range (N + 1), f r (X j ω) = ∑ j : Fin (N + 1), f r (X j ω) :=
          fun r => (Fin.sum_univ_eq_sum_range (fun j => f r (X j ω)) (N + 1)).symm
        simp_rw [hsum_fin]
        rw [Fintype.prod_sum, mul_assoc, Finset.sum_mul, ← Complex.ofReal_pow, inv_pow]
      simp only [Iseq, J]
      rw [hexp, integral_const_mul, integral_finsetSum _ fun t _ => hJ_int t]
    have hgood : ∀ t : Fin k → Fin (N + 1),
        (Function.Injective t ∧ ∀ r, m ≤ (t r).val) → J t = RHS := by
      intro t ⟨ht_inj, ht_ge⟩
      let idx : Fin (m + k) → ℕ :=
        Fin.addCases (fun s : Fin m => s.val) (fun r : Fin k => (t r).val)
      have hidx_inj : Function.Injective idx := by
        intro a
        refine Fin.addCases (motive := fun a => ∀ b, idx a = idx b → a = b)
          (fun sa b => ?_) (fun ra b => ?_) a
        · refine Fin.addCases (motive := fun b => idx (Fin.castAdd k sa) = idx b →
              Fin.castAdd k sa = b) (fun sb hab => ?_) (fun rb hab => ?_) b
          · simp only [idx, Fin.addCases_left] at hab
            exact congrArg (Fin.castAdd k) (Fin.ext hab)
          · simp only [idx, Fin.addCases_left, Fin.addCases_right] at hab
            have := sa.isLt
            have := ht_ge rb
            omega
        · refine Fin.addCases (motive := fun b => idx (Fin.natAdd m ra) = idx b →
              Fin.natAdd m ra = b) (fun sb hab => ?_) (fun rb hab => ?_) b
          · simp only [idx, Fin.addCases_left, Fin.addCases_right] at hab
            have := sb.isLt
            have := ht_ge ra
            omega
          · simp only [idx, Fin.addCases_right] at hab
            exact congrArg (Fin.natAdd m) (ht_inj (Fin.ext hab))
      let F : (Fin (m + k) → ℝ) → ℂ := fun v =>
        (∏ r : Fin k, f r (v (Fin.natAdd m r))) * (∏ s : Fin m, g s (v (Fin.castAdd k s)))
      have hF_meas : Measurable F :=
        (Finset.measurable_prod _ fun r _ => (hf_meas r).comp (measurable_pi_apply _)).mul
          (Finset.measurable_prod _ fun s _ => (hg_meas s).comp (measurable_pi_apply _))
      have h := integral_comp_injective hX hexch idx hidx_inj hF_meas
      have hL : (fun ω => F (fun i => X (idx i) ω)) =
          fun ω => (∏ r : Fin k, f r (X (t r) ω)) * (∏ s : Fin m, g s (X s ω)) := by
        ext ω
        simp [F, idx]
      have hR : (fun ω => F (fun i => X i ω)) =
          fun ω => (∏ r : Fin k, f r (X (m + r) ω)) * (∏ s : Fin m, g s (X s ω)) := by
        ext ω
        simp [F]
      rw [hL, hR] at h
      exact h
    set Bad : Finset (Fin k → Fin (N + 1)) :=
      Finset.univ.filter (fun t => ¬ (Function.Injective t ∧ ∀ r, m ≤ (t r).val))
    have hdiff_eq : Iseq N - RHS =
        Complex.ofReal ((((N : ℝ) + 1) ^ k)⁻¹) * ∑ t ∈ Bad, (J t - RHS) := by
      rw [hIseq_eq]
      have hcard_univ : ((Finset.univ : Finset (Fin k → Fin (N + 1))).card : ℂ) =
          Complex.ofReal (((N : ℝ) + 1) ^ k) := by
        simp
      have hRHS_sum : RHS = Complex.ofReal ((((N : ℝ) + 1) ^ k)⁻¹) *
          ∑ _t : Fin k → Fin (N + 1), RHS := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_univ, ← mul_assoc, ← Complex.ofReal_mul]
        have hne : ((N : ℝ) + 1) ^ k ≠ 0 := by positivity
        rw [inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
      conv_lhs => rw [hRHS_sum]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Fin k → Fin (N + 1) => ¬ (Function.Injective t ∧ ∀ r, m ≤ (t r).val))]
      have hzero_good : ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (N + 1) =>
          ¬ ¬ (Function.Injective t ∧ ∀ r, m ≤ (t r).val)), (J t - RHS) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ht
        rw [hgood t ht, sub_self]
      rw [hzero_good, add_zero]
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (((N : ℝ) + 1) ^ k)⁻¹ * ‖∑ t ∈ Bad, (J t - RHS)‖
        ≤ (((N : ℝ) + 1) ^ k)⁻¹ * ∑ t ∈ Bad, ‖J t - RHS‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (((N : ℝ) + 1) ^ k)⁻¹ * ∑ _t ∈ Bad, (2 * (D ^ k * D ^ m)) := by
          gcongr with t _
          exact (norm_sub_le _ _).trans (by linarith [hJ_norm t, hRHS_norm])
      _ = (((N : ℝ) + 1) ^ k)⁻¹ * ((Bad.card : ℝ) * (2 * (D ^ k * D ^ m))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N : ℝ) + 1) ^ k)⁻¹ *
            ((((k * m + k * k : ℕ) : ℝ) * ((N : ℝ) + 1) ^ (k - 1)) * (2 * (D ^ k * D ^ m))) := by
          have hbad : (Bad.card : ℝ) ≤ ((k * m + k * k : ℕ) : ℝ) * ((N : ℝ) + 1) ^ (k - 1) := by
            have := card_bad_tuples_le k m N hk
            exact_mod_cast this
          gcongr
      _ = ((k * m + k * k : ℕ) : ℝ) * (2 * (D ^ k * D ^ m)) * ((N : ℝ) + 1)⁻¹ := by
          have hpow : ((N : ℝ) + 1) ^ k = ((N : ℝ) + 1) ^ (k - 1) * ((N : ℝ) + 1) := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hpow]
          have hne1 : ((N : ℝ) + 1) ≠ 0 := by positivity
          have hne2 : ((N : ℝ) + 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne1
          field_simp
  exact tendsto_nhds_unique htend_LHS htend_RHS

private lemma integral_prod_cesaroLim
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {k : ℕ} (f : Fin k → ℝ → ℂ) (hf_meas : ∀ r, Measurable (f r))
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ r x, ‖f r x‖ ≤ C) :
    ∫ ω, ∏ r : Fin k, cesaroLim X μ (f r) ω ∂μ =
      ∫ ω, ∏ r : Fin k, f r (X r ω) ∂μ := by
  have h := integral_prod_cesaroLim_mul_X hX hexch f hf_meas (m := 0)
    (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) hC hf_bdd (fun s => Fin.elim0 s)
  simpa using h

private lemma integral_cesaroLim_eq
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {f : ℝ → ℂ} (hf_meas : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    ∫ ω, cesaroLim X μ f ω ∂μ = ∫ ω, f (X 0 ω) ∂μ := by
  have h := integral_prod_cesaroLim hX hexch (k := 1) (fun _ => f) (fun _ => hf_meas) hC
    (fun _ => hf_bdd)
  simpa using h

end Cesaro

-- ============================================================================
-- Section 3: Measure-Level Hardy Uncertainty Principle
-- ============================================================================

section Hardy

private lemma hardy_quadrant_I_pos {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F)
    (hF_real : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ M * Real.exp (-a * t ^ 2 / 2))
    (hF_im : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (a * z.im ^ 2 / 2))
    {z : ℂ} (hzre : 0 < z.re) (hzim : 0 < z.im) :
    ‖Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z‖ ≤ M := by
  have hz_ne : z ≠ 0 := fun h => by simp [h] at hzre
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set θ : ℝ := Real.arctan (z.im / z.re)
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (div_pos hzim hzre)
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set ζ : ℂ := (Real.log ‖z‖ : ℂ) + (θ : ℂ) * I
  have hζ_exp : Complex.exp ζ = z := by
    have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
      have h1 : 1 + (z.im / z.re) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.re ^ 2 := by
        field_simp
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hzre.le]
      congr 1
      rw [Complex.norm_def, Complex.normSq_apply]
      ring_nf
    apply Complex.ext
    · rw [Complex.exp_re]
      simp only [ζ, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]
      rw [Real.exp_log hz_norm_pos, Real.cos_arctan, hsq]
      field_simp
    · rw [Complex.exp_im]
      simp only [ζ, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]
      rw [Real.exp_log hz_norm_pos, Real.sin_arctan, hsq]
      field_simp
  have hζ_im : ζ.im = θ := by simp [ζ]
  have hbound_delta : ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 - θ →
      ‖Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z‖ ≤
        M * Real.exp (a * (Real.tan δ / 4) * (z ^ 2).im) := by
    intro δ hδ_pos hδ_lt
    set b : ℝ := Real.pi / 2 - δ
    have hb_gt_θ : θ < b := by simp only [b]; linarith
    have hb_pos : 0 < b := lt_trans hθ_pos hb_gt_θ
    have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith
    set α : ℝ := Real.tan δ / 4
    have hα_pos : 0 < α := by
      have htan : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two hδ_pos hδ_lt_pi2
      simp only [α]; linarith
    set K : ℂ → ℂ := fun w =>
      Complex.exp (((a / 2 : ℂ) + I * ((a * α : ℝ) : ℂ)) * w ^ 2) * F w
    have hK_norm_le : ∀ w : ℂ, ‖K w‖ ≤
        M * Real.exp ((a / 2) * w.re ^ 2 - 2 * a * α * w.re * w.im) := by
      intro w
      have hre : (((a / 2 : ℂ) + I * ((a * α : ℝ) : ℂ)) * w ^ 2).re =
          (a / 2) * (w.re ^ 2 - w.im ^ 2) - 2 * a * α * w.re * w.im := by
        simp [sq, mul_re, mul_im]
        ring
      calc ‖K w‖
          = Real.exp (((a / 2) * (w.re ^ 2 - w.im ^ 2) - 2 * a * α * w.re * w.im)) * ‖F w‖ := by
            simp only [K, norm_mul, Complex.norm_exp, hre]
        _ ≤ Real.exp ((a / 2) * (w.re ^ 2 - w.im ^ 2) - 2 * a * α * w.re * w.im) *
              (M * Real.exp (a * w.im ^ 2 / 2)) := by
            gcongr; exact hF_im w
        _ = M * Real.exp ((a / 2) * w.re ^ 2 - 2 * a * α * w.re * w.im) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            congr 2
            ring
    set G : ℂ → ℂ := fun u => K (Complex.exp u)
    have hG_diff : Differentiable ℂ G := by
      have hK_diff : Differentiable ℂ K := by
        refine (Differentiable.cexp ?_).mul hF
        exact (differentiable_const _).mul (differentiable_id.pow 2)
      exact hK_diff.comp Complex.differentiable_exp
    have hG_strip : ‖G ζ‖ ≤ M := by
      refine PhragmenLindelof.horizontal_strip (a := 0) (b := b) (C := M)
        hG_diff.diffContOnCl ?_ ?_ ?_ (by rw [hζ_im]; exact hθ_pos.le)
        (by rw [hζ_im]; exact hb_gt_θ.le)
      · refine ⟨2, ?_, a / 2, ?_⟩
        · rw [sub_zero, lt_div_iff₀ hb_pos]
          have : b < Real.pi / 2 := by simp [b]; linarith
          linarith
        · refine Asymptotics.IsBigO.of_bound M ?_
          rw [Filter.eventually_inf_principal]
          refine Filter.Eventually.of_forall fun u hu => ?_
          simp only [Set.mem_preimage, Set.mem_Ioo] at hu
          have hu_lt : u.im < Real.pi / 2 := lt_trans hu.2 (by simp [b]; linarith)
          set w : ℂ := Complex.exp u
          have hw_re_pos : 0 < w.re := by
            rw [Complex.exp_re]
            exact mul_pos (Real.exp_pos _)
              (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu_lt⟩)
          have hw_im_pos : 0 < w.im := by
            rw [Complex.exp_im]
            exact mul_pos (Real.exp_pos _)
              (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith))
          have hw_re_le : w.re ^ 2 ≤ Real.exp (2 * |u.re|) := by
            have h1 : w.re ≤ Real.exp u.re := by
              rw [Complex.exp_re]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
            calc w.re ^ 2 ≤ (Real.exp u.re) ^ 2 := by nlinarith
              _ = Real.exp (2 * u.re) := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp (2 * |u.re|) := Real.exp_le_exp.mpr (by nlinarith [le_abs_self u.re])
          have hcross : 0 ≤ 2 * a * α * w.re * w.im := by positivity
          have hexp_le : (a / 2) * w.re ^ 2 - 2 * a * α * w.re * w.im ≤
              (a / 2) * Real.exp (2 * |u.re|) := by
            nlinarith
          calc ‖G u‖
              ≤ M * Real.exp ((a / 2) * w.re ^ 2 - 2 * a * α * w.re * w.im) := hK_norm_le w
            _ ≤ M * Real.exp ((a / 2) * Real.exp (2 * |u.re|)) := by gcongr
            _ = M * ‖Real.exp ((a / 2) * Real.exp (2 * |u.re|))‖ := by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      · intro u hu
        have hw : Complex.exp u = (Real.exp u.re : ℂ) := by
          apply Complex.ext
          · simp [Complex.exp_re, hu]
          · simp [Complex.exp_im, hu]
        have hre : (((a / 2 : ℂ) + I * ((a * α : ℝ) : ℂ)) * ((Real.exp u.re : ℂ) ^ 2)).re =
            a * (Real.exp u.re) ^ 2 / 2 := by
          simp only [sq, mul_re, add_re, div_ofNat_re, ofReal_re, I_re, ofReal_im, I_im,
            mul_im, add_im, div_ofNat_im]
          ring
        calc ‖G u‖
            = Real.exp (a * (Real.exp u.re) ^ 2 / 2) * ‖F (Real.exp u.re : ℂ)‖ := by
              simp only [G, K, hw, norm_mul, Complex.norm_exp, hre]
          _ ≤ Real.exp (a * (Real.exp u.re) ^ 2 / 2) *
                (M * Real.exp (-a * (Real.exp u.re) ^ 2 / 2)) := by
              gcongr; exact hF_real (Real.exp u.re) (Real.exp_pos _).le
          _ = M := by
              rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
              have hzero : a * Real.exp u.re ^ 2 / 2 + -a * Real.exp u.re ^ 2 / 2 = 0 := by ring
              rw [hzero, Real.exp_zero, mul_one]
      · intro u hu
        set w : ℂ := Complex.exp u
        have hw_re : w.re = Real.exp u.re * Real.sin δ := by
          rw [Complex.exp_re, hu, Real.cos_pi_div_two_sub]
        have hw_im : w.im = Real.exp u.re * Real.cos δ := by
          rw [Complex.exp_im, hu, Real.sin_pi_div_two_sub]
        have hcos_pos : 0 < Real.cos δ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ_lt_pi2⟩
        have hcancel : (a / 2) * w.re ^ 2 - 2 * a * α * w.re * w.im = 0 := by
          rw [hw_re, hw_im]
          simp only [α, Real.tan_eq_sin_div_cos]
          have hcos_ne : Real.cos δ ≠ 0 := hcos_pos.ne'
          field_simp
          ring
        calc ‖G u‖
            ≤ M * Real.exp ((a / 2) * w.re ^ 2 - 2 * a * α * w.re * w.im) := hK_norm_le w
          _ = M := by rw [hcancel, Real.exp_zero, mul_one]
    have hK_eq : ‖K z‖ =
        ‖Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z‖ *
          Real.exp (-(a * α * (z ^ 2).im)) := by
      have hexp : ((a / 2 : ℂ) + I * ((a * α : ℝ) : ℂ)) * z ^ 2 =
          (a : ℂ) * z ^ 2 / 2 + I * ((a * α : ℝ) : ℂ) * z ^ 2 := by ring
      have hre2 : (I * ((a * α : ℝ) : ℂ) * z ^ 2).re = -(a * α * (z ^ 2).im) := by
        simp [mul_re, mul_im]
      simp only [K, hexp, Complex.exp_add, norm_mul, Complex.norm_exp]
      rw [hre2]
      ring
    have hKz : ‖K z‖ ≤ M := by simpa [G, hζ_exp] using hG_strip
    rw [hK_eq] at hKz
    have hpos : 0 < Real.exp (a * α * (z ^ 2).im) := Real.exp_pos _
    calc ‖Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z‖
        = (‖Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z‖ *
            Real.exp (-(a * α * (z ^ 2).im))) * Real.exp (a * α * (z ^ 2).im) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ M * Real.exp (a * α * (z ^ 2).im) := by gcongr
  have htend : Tendsto (fun n : ℕ => (Real.pi / 2 - θ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul (Real.pi / 2 - θ)
  have hRHS : Tendsto
      (fun n : ℕ => M * Real.exp (a * (Real.tan ((Real.pi / 2 - θ) / ((n : ℝ) + 2)) / 4) *
        (z ^ 2).im)) atTop (𝓝 M) := by
    have htan : Tendsto (fun n : ℕ => Real.tan ((Real.pi / 2 - θ) / ((n : ℝ) + 2)))
        atTop (𝓝 (Real.tan 0)) :=
      (Real.continuousAt_tan.mpr (by simp [Real.cos_zero])).tendsto.comp htend
    have h2 : Tendsto
        (fun n : ℕ => M * Real.exp (a * (Real.tan ((Real.pi / 2 - θ) / ((n : ℝ) + 2)) / 4) *
          (z ^ 2).im))
        atTop (𝓝 (M * Real.exp (a * (Real.tan 0 / 4) * (z ^ 2).im))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp
        (((htan.div_const 4).const_mul a).mul_const (z ^ 2).im)).const_mul M
    simpa [Real.tan_zero] using h2
  refine ge_of_tendsto hRHS (Filter.Eventually.of_forall fun n => ?_)
  have hpos : 0 < (Real.pi / 2 - θ) / ((n : ℝ) + 2) :=
    div_pos (by linarith) (by positivity)
  have hlt : (Real.pi / 2 - θ) / ((n : ℝ) + 2) < Real.pi / 2 - θ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact hbound_delta _ hpos hlt

private lemma hardy_quadrant_I {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F)
    (hF_real : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ M * Real.exp (-a * t ^ 2 / 2))
    (hF_im : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (a * z.im ^ 2 / 2))
    {z : ℂ} (hzre : 0 ≤ z.re) (hzim : 0 ≤ z.im) :
    ‖Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z‖ ≤ M := by
  set seq : ℕ → ℂ := fun n =>
    z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I
  have hseq_tend : Tendsto seq atTop (𝓝 z) := by
    have hinv : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinvC : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hinv
    have h1 := (tendsto_const_nhds (x := z)).add hinvC
    have h2 := h1.add (hinvC.mul_const I)
    simpa [seq] using h2
  have hcont : Continuous (fun w : ℂ => ‖Complex.exp ((a : ℂ) * w ^ 2 / 2) * F w‖) :=
    (((continuous_const.mul (continuous_id.pow 2)).div_const 2).cexp.mul hF.continuous).norm
  refine le_of_tendsto (hcont.continuousAt.tendsto.comp hseq_tend)
    (Filter.Eventually.of_forall fun n => ?_)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  refine hardy_quadrant_I_pos ha hM hF hF_real hF_im ?_ ?_
  · simp only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    linarith
  · simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero]
    linarith

private theorem hardy_measure_charFun {a : ℝ} (ha : 0 < a) {ν : Measure ℝ}
    (hν : ν ≤ gaussianReal 0 ⟨a, ha.le⟩)
    (hcf : ∀ t : ℝ, ‖charFun ν t‖ ≤ Real.exp (-a * t ^ 2 / 2)) :
    ∀ t : ℝ, charFun ν t = (ν.real Set.univ : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by
  set a_nn : ℝ≥0 := ⟨a, ha.le⟩
  set γ : Measure ℝ := gaussianReal 0 a_nn
  have hγ_prob : IsProbabilityMeasure γ := by dsimp only [γ]; infer_instance
  have hfin : IsFiniteMeasure ν :=
    ⟨(hν Set.univ).trans_lt (measure_lt_top γ Set.univ)⟩
  have hint : ∀ y : ℝ, Integrable (fun x : ℝ => Real.exp (y * x)) ν :=
    fun y => (integrable_exp_mul_gaussianReal y).mono_measure hν
  have hexpSet : integrableExpSet id ν = Set.univ := by
    ext y
    simpa [integrableExpSet] using hint y
  have hmgf_le : ∀ y : ℝ, mgf id ν y ≤ Real.exp (a * y ^ 2 / 2) := by
    intro y
    calc mgf id ν y
        = ∫ x, Real.exp (y * x) ∂ν := rfl
      _ ≤ ∫ x, Real.exp (y * x) ∂γ :=
          integral_mono_measure hν (ae_of_all _ fun x => (Real.exp_pos _).le)
            (integrable_exp_mul_gaussianReal y)
      _ = Real.exp (a * y ^ 2 / 2) := by
          have := congr_fun (mgf_id_gaussianReal (μ := 0) (v := a_nn)) y
          have hcoe : (a_nn : ℝ) = a := rfl
          simpa [γ, mgf, hcoe] using this
  set F : ℂ → ℂ := fun z => complexMGF id ν (I * z)
  have hF_diff : Differentiable ℂ F := by
    have hcm : Differentiable ℂ (complexMGF id ν) := by
      have h1 := differentiableOn_complexMGF (X := id) (μ := ν)
      rw [hexpSet, interior_univ] at h1
      exact differentiableOn_univ.mp (by simpa using h1)
    exact hcm.comp (differentiable_id.const_mul I)
  have hF_real_eq : ∀ t : ℝ, F (t : ℂ) = charFun ν t := by
    intro t
    simp only [F, mul_comm I (t : ℂ)]
    exact complexMGF_id_mul_I t
  have hF_im : ∀ z : ℂ, ‖F z‖ ≤ 1 * Real.exp (a * z.im ^ 2 / 2) := by
    intro z
    rw [one_mul]
    calc ‖F z‖
        ≤ mgf id ν (I * z).re := norm_complexMGF_le_mgf
      _ = mgf id ν (-z.im) := by simp
      _ ≤ Real.exp (a * (-z.im) ^ 2 / 2) := hmgf_le (-z.im)
      _ = Real.exp (a * z.im ^ 2 / 2) := by ring_nf
  have hF_real_le : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ 1 * Real.exp (-a * t ^ 2 / 2) := by
    intro t _
    rw [one_mul, hF_real_eq]
    exact hcf t
  have hF_conj : ∀ z : ℂ, starRingEnd ℂ (F (starRingEnd ℂ z)) = F (-z) := by
    intro z
    simp only [F, complexMGF, id_eq]
    rw [← integral_conj]
    congr 1 with x
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hF_neg_diff : Differentiable ℂ (fun z => F (-z)) := hF_diff.comp differentiable_neg
  have hF_neg_real_le : ∀ t : ℝ, 0 ≤ t → ‖F (-(t : ℂ))‖ ≤ 1 * Real.exp (-a * t ^ 2 / 2) := by
    intro t _
    rw [one_mul, ← Complex.ofReal_neg, hF_real_eq]
    simpa [neg_sq] using hcf (-t)
  have hF_neg_im : ∀ z : ℂ, ‖F (-z)‖ ≤ 1 * Real.exp (a * z.im ^ 2 / 2) := by
    intro z
    simpa using hF_im (-z)
  set H : ℂ → ℂ := fun z => Complex.exp ((a : ℂ) * z ^ 2 / 2) * F z
  have hH_bdd : ∀ z : ℂ, ‖H z‖ ≤ 1 := by
    intro z
    rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
    · exact hardy_quadrant_I ha zero_le_one hF_diff hF_real_le hF_im hre him
    · set w : ℂ := starRingEnd ℂ z
      have hwre : 0 ≤ w.re := by simpa [w] using hre
      have hwim : 0 ≤ w.im := by simp [w]; linarith
      have hEq : starRingEnd ℂ (H z) = Complex.exp ((a : ℂ) * w ^ 2 / 2) * F (-w) := by
        have h1 : starRingEnd ℂ (F z) = F (-w) := by
          have := hF_conj w
          simpa [w] using this
        simp only [H, map_mul, h1]
        congr 1
        rw [← Complex.exp_conj]
        congr 1
        simp [w, map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]
      rw [← Complex.norm_conj (H z), hEq]
      exact hardy_quadrant_I ha zero_le_one hF_neg_diff hF_neg_real_le hF_neg_im hwre hwim
    · set w : ℂ := -starRingEnd ℂ z
      have hwre : 0 ≤ w.re := by simp [w]; linarith
      have hwim : 0 ≤ w.im := by simpa [w] using him
      have hEq : starRingEnd ℂ (H z) = Complex.exp ((a : ℂ) * w ^ 2 / 2) * F w := by
        have h1 : starRingEnd ℂ (F z) = F w := by
          have := hF_conj (starRingEnd ℂ z)
          simpa [w] using this
        simp only [H, map_mul, h1]
        congr 1
        rw [← Complex.exp_conj]
        congr 1
        have hw2 : w ^ 2 = (starRingEnd ℂ z) ^ 2 := by simp [w]
        rw [hw2]
        simp [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]
      rw [← Complex.norm_conj (H z), hEq]
      exact hardy_quadrant_I ha zero_le_one hF_diff hF_real_le hF_im hwre hwim
    · set w : ℂ := -z
      have hwre : 0 ≤ w.re := by simp [w]; linarith
      have hwim : 0 ≤ w.im := by simp [w]; linarith
      have hEq : H z = Complex.exp ((a : ℂ) * w ^ 2 / 2) * F (-w) := by
        simp [H, w]
      rw [hEq]
      exact hardy_quadrant_I ha zero_le_one hF_neg_diff hF_neg_real_le hF_neg_im hwre hwim
  have hH_diff : Differentiable ℂ H :=
    (((differentiable_const _).mul (differentiable_id.pow 2)).div_const 2).cexp.mul hF_diff
  have hH_isBdd : Bornology.IsBounded (Set.range H) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨z, rfl⟩; exact hH_bdd z⟩
  obtain ⟨κ, hκ⟩ := hH_diff.exists_const_forall_eq_of_bounded hH_isBdd
  have hκ_val : κ = (ν.real Set.univ : ℂ) := by
    have h0 := hκ 0
    simp only [H, sq, mul_zero, zero_div, Complex.exp_zero, one_mul, F, complexMGF, id_eq,
      zero_mul, integral_const, mul_one, real_smul] at h0
    exact h0.symm
  intro t
  have ht := hκ (t : ℂ)
  rw [hκ_val] at ht
  simp only [H, hF_real_eq] at ht
  calc charFun ν t
      = Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) *
          (Complex.exp ((a : ℂ) * (t : ℂ) ^ 2 / 2) * charFun ν t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have : -(a : ℂ) * (t : ℂ) ^ 2 / 2 + (a : ℂ) * (t : ℂ) ^ 2 / 2 = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = (ν.real Set.univ : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by
        rw [ht, mul_comm]

end Hardy

-- ============================================================================
-- Section 4: Variance-Zero Argument for |Phi(t)|^2 = exp(-a t^2 / 2)
-- ============================================================================

section VarianceZero

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

private noncomputable def phiFn (X : ℕ → Ω → ℝ) (μ : Measure Ω) (t : ℝ) (ω : Ω) : ℂ :=
  cesaroLim X μ (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I)) ω

private lemma norm_cexp_mul_I (t x : ℝ) :
    ‖Complex.exp ((t : ℂ) * (x : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [mul_re]

private lemma phiFn_spec
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (t : ℝ) :
    Measurable (phiFn X μ t) ∧ (∀ ω, ‖phiFn X μ t ω‖ ≤ 1) := by
  have hs := cesaroLim_spec hX hexch (f := fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I))
    (by fun_prop) zero_le_one (fun x => by rw [norm_cexp_mul_I])
  exact ⟨hs.1, hs.2.1⟩

private lemma phiFn_neg_ae
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (t : ℝ) :
    phiFn X μ (-t) =ᵐ[μ] fun ω => starRingEnd ℂ (phiFn X μ t ω) := by
  have hconj := cesaroLim_conj hX hexch (f := fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I))
    (by fun_prop) zero_le_one (fun x => by rw [norm_cexp_mul_I])
  have heq : (fun x : ℝ => starRingEnd ℂ (Complex.exp ((t : ℂ) * (x : ℂ) * I))) =
      fun x : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I) := by
    ext x
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [heq] at hconj
  exact hconj

private lemma phiFn_mul_neg_ae
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (t : ℝ) :
    (fun ω => phiFn X μ t ω * phiFn X μ (-t) ω) =ᵐ[μ]
      fun ω => ((‖phiFn X μ t ω‖ ^ 2 : ℝ) : ℂ) := by
  filter_upwards [phiFn_neg_ae hX hexch t] with ω hω
  rw [hω, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma integral_norm_sq_phiFn
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {a : ℝ} (ha : 0 ≤ a)
    (hdiff : μ.map (fun ω => X 0 ω - X 1 ω) = gaussianReal 0 (⟨a, ha⟩ : ℝ≥0))
    (s : ℝ) :
    ∫ ω, ‖phiFn X μ s ω‖ ^ 2 ∂μ = Real.exp (-a * s ^ 2 / 2) := by
  let f : Fin 2 → ℝ → ℂ := fun r x =>
    if r = 0 then Complex.exp ((s : ℂ) * (x : ℂ) * I)
    else Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I)
  have hf_meas : ∀ r : Fin 2, Measurable (f r) := by
    intro r
    fin_cases r
    · change Measurable fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * I); fun_prop
    · change Measurable fun x : ℝ => Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I); fun_prop
  have hf_bdd : ∀ r : Fin 2, ∀ x : ℝ, ‖f r x‖ ≤ 1 := by
    intro r x
    fin_cases r
    · change ‖Complex.exp ((s : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
    · change ‖Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
  have hprod := integral_prod_cesaroLim hX hexch f hf_meas zero_le_one hf_bdd
  have hL : ∫ ω, ∏ r : Fin 2, cesaroLim X μ (f r) ω ∂μ =
      ((∫ ω, ‖phiFn X μ s ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [phiFn_mul_neg_ae hX hexch s] with ω hω
    simpa [Fin.prod_univ_two, f, phiFn] using hω
  have hR : ∫ ω, ∏ r : Fin 2, f r (X r ω) ∂μ = ((Real.exp (-a * s ^ 2 / 2) : ℝ) : ℂ) := by
    have hpt : (fun ω => ∏ r : Fin 2, f r (X r ω)) =
        fun ω => Complex.exp ((s : ℂ) * ((X 0 ω - X 1 ω : ℝ) : ℂ) * I) := by
      ext ω
      simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, f, ite_true, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ite_false, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsub_meas : Measurable (fun ω => X 0 ω - X 1 ω) := (hX 0).sub (hX 1)
    have him := integral_map (μ := μ) hsub_meas.aemeasurable
      (f := fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * I)) (by fun_prop)
    have hcf := charFun_gaussianReal (μ := 0) (v := (⟨a, ha⟩ : ℝ≥0)) s
    rw [hpt, ← him, ← charFun_apply_real, hdiff, hcf]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_exp]
    congr 1
    change -((a : ℂ) * (s : ℂ) ^ 2 / 2) = _
    push_cast
    ring
  rw [hL, hR] at hprod
  exact Complex.ofReal_injective hprod

private theorem norm_sq_phiFn_ae_eq
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {a : ℝ} (ha : 0 < a)
    (hdiff : μ.map (fun ω => X 0 ω - X 1 ω) = gaussianReal 0 (⟨a, ha.le⟩ : ℝ≥0))
    (t : ℝ) :
    (fun ω => ‖phiFn X μ t ω‖ ^ 2) =ᵐ[μ] fun _ => Real.exp (-a * t ^ 2 / 2) := by
  set W : Ω → ℝ := fun ω => ‖phiFn X μ t ω‖ ^ 2
  have hW_meas : Measurable W := ((phiFn_spec hX hexch t).1.norm).pow_const 2
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω => sq_nonneg _
  have hW_le_one : ∀ ω, W ω ≤ 1 := fun ω => by
    have h1 := (phiFn_spec hX hexch t).2 ω
    nlinarith [norm_nonneg (phiFn X μ t ω)]
  have hW_int : Integrable W μ :=
    Integrable.of_bound hW_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hW_nonneg ω)]; exact hW_le_one ω)
  have hsub_meas : Measurable (fun ω => X 0 ω - X 1 ω) := (hX 0).sub (hX 1)
  set μW : Measure Ω := μ.withDensity (fun ω => ENNReal.ofReal (W ω))
  set νt : Measure ℝ := μW.map (fun ω => X 0 ω - X 1 ω)
  have hμW_le : μW ≤ μ := by
    rw [Measure.le_iff]
    intro A hA
    rw [withDensity_apply _ hA]
    calc ∫⁻ ω in A, ENNReal.ofReal (W ω) ∂μ
        ≤ ∫⁻ _ω in A, (1 : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' hA fun ω _ =>
            (ENNReal.ofReal_le_ofReal (hW_le_one ω)).trans_eq ENNReal.ofReal_one
      _ = μ A := by simp
  have hνt_le : νt ≤ gaussianReal 0 (⟨a, ha.le⟩ : ℝ≥0) := by
    rw [← hdiff, Measure.le_iff]
    intro B hB
    dsimp only [νt]
    rw [Measure.map_apply hsub_meas hB, Measure.map_apply hsub_meas hB]
    exact hμW_le _
  have hνt_mass : νt.real Set.univ = Real.exp (-a * t ^ 2 / 2) := by
    have h1 : νt Set.univ = ENNReal.ofReal (Real.exp (-a * t ^ 2 / 2)) := by
      dsimp only [νt]
      rw [Measure.map_apply hsub_meas MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ hW_nonneg)]
      congr 1
      exact integral_norm_sq_phiFn hX hexch ha.le hdiff t
    rw [Measure.real, h1, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  -- Fourier formula for νt
  have hcf_νt : ∀ s : ℝ, charFun νt s = ((∫ ω, W ω * ‖phiFn X μ s ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro s
    have h1 : charFun νt s =
        ∫ ω, ((W ω : ℝ) : ℂ) * Complex.exp ((s : ℂ) * ((X 0 ω - X 1 ω : ℝ) : ℂ) * I) ∂μ := by
      dsimp only [νt, μW]
      rw [charFun_apply_real, integral_map hsub_meas.aemeasurable (by fun_prop),
        integral_withDensity_eq_integral_toReal_smul
          (f := fun ω => ENNReal.ofReal (W ω))
          (ENNReal.measurable_ofReal.comp hW_meas) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1 with ω
      rw [ENNReal.toReal_ofReal (hW_nonneg ω), Complex.real_smul]
    rw [h1]
    let f2 : Fin 2 → ℝ → ℂ := fun r x =>
      if r = 0 then Complex.exp ((t : ℂ) * (x : ℂ) * I)
      else Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I)
    let g2 : Fin 2 → ℝ → ℂ := fun r x =>
      if r = 0 then Complex.exp ((s : ℂ) * (x : ℂ) * I)
      else Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I)
    have hf2_meas : ∀ r : Fin 2, Measurable (f2 r) := by
      intro r
      fin_cases r
      · change Measurable fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I); fun_prop
      · change Measurable fun x : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I); fun_prop
    have hg2_meas : ∀ r : Fin 2, Measurable (g2 r) := by
      intro r
      fin_cases r
      · change Measurable fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * I); fun_prop
      · change Measurable fun x : ℝ => Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I); fun_prop
    have hf2_bdd : ∀ r : Fin 2, ∀ x : ℝ, ‖f2 r x‖ ≤ 1 := by
      intro r x
      fin_cases r
      · change ‖Complex.exp ((t : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
      · change ‖Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
    have hg2_bdd : ∀ r : Fin 2, ∀ x : ℝ, ‖g2 r x‖ ≤ 1 := by
      intro r x
      fin_cases r
      · change ‖Complex.exp ((s : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
      · change ‖Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
    have hstep1 : ∫ ω, ((W ω : ℝ) : ℂ) * Complex.exp ((s : ℂ) * ((X 0 ω - X 1 ω : ℝ) : ℂ) * I) ∂μ =
        ∫ ω, (∏ r : Fin 2, cesaroLim X μ (f2 r) ω) * (∏ r : Fin 2, g2 r (X r ω)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [phiFn_mul_neg_ae hX hexch t] with ω hω
      have hexp : Complex.exp ((s : ℂ) * ((X 0 ω - X 1 ω : ℝ) : ℂ) * I) =
          ∏ r : Fin 2, g2 r (X r ω) := by
        simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, g2, ite_true, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, ite_false, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hprod_f : ∏ r : Fin 2, cesaroLim X μ (f2 r) ω = ((W ω : ℝ) : ℂ) := by
        simpa [Fin.prod_univ_two, f2, phiFn, W] using hω
      rw [hexp, hprod_f]
    have hstep2 := integral_prod_cesaroLim_mul_X hX hexch f2 hf2_meas g2 hg2_meas
      zero_le_one hf2_bdd hg2_bdd
    let h4 : Fin 4 → ℝ → ℂ := fun r x =>
      match r.val with
      | 0 => Complex.exp ((s : ℂ) * (x : ℂ) * I)
      | 1 => Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I)
      | 2 => Complex.exp ((t : ℂ) * (x : ℂ) * I)
      | _ => Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I)
    have hh4_meas : ∀ r : Fin 4, Measurable (h4 r) := by
      intro r
      fin_cases r
      · change Measurable fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * I); fun_prop
      · change Measurable fun x : ℝ => Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I); fun_prop
      · change Measurable fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I); fun_prop
      · change Measurable fun x : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I); fun_prop
    have hh4_bdd : ∀ r : Fin 4, ∀ x : ℝ, ‖h4 r x‖ ≤ 1 := by
      intro r x
      fin_cases r
      · change ‖Complex.exp ((s : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
      · change ‖Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
      · change ‖Complex.exp ((t : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
      · change ‖Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * I)‖ ≤ 1; rw [norm_cexp_mul_I]
    have hstep3 := integral_prod_cesaroLim hX hexch h4 hh4_meas zero_le_one hh4_bdd
    have hmatch : (fun ω => (∏ r : Fin 2, f2 r (X (2 + r) ω)) * (∏ r : Fin 2, g2 r (X r ω))) =
        fun ω => ∏ r : Fin 4, h4 r (X r ω) := by
      ext ω
      simp only [Fin.prod_univ_two, Fin.prod_univ_four, f2, g2, h4]
      norm_num
      ring
    rw [hstep1, hstep2, hmatch, ← hstep3, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [phiFn_mul_neg_ae hX hexch s, phiFn_mul_neg_ae hX hexch t] with ω hωs hωt
    have hlhs : ∏ r : Fin 4, cesaroLim X μ (h4 r) ω =
        (phiFn X μ s ω * phiFn X μ (-s) ω) * (phiFn X μ t ω * phiFn X μ (-t) ω) := by
      rw [Fin.prod_univ_four]
      change (((phiFn X μ s ω * phiFn X μ (-s) ω) * phiFn X μ t ω) * phiFn X μ (-t) ω) = _
      ring
    rw [hlhs, hωs, hωt]
    dsimp only [W]
    push_cast
    ring
  have hcf_le : ∀ s : ℝ, ‖charFun νt s‖ ≤ Real.exp (-a * s ^ 2 / 2) := by
    intro s
    rw [hcf_νt s, Complex.norm_real]
    have hprod_nonneg : ∀ ω, 0 ≤ W ω * ‖phiFn X μ s ω‖ ^ 2 :=
      fun ω => mul_nonneg (hW_nonneg ω) (sq_nonneg _)
    have hprod_int : Integrable (fun ω => W ω * ‖phiFn X μ s ω‖ ^ 2) μ :=
      Integrable.of_bound
        (hW_meas.mul ((phiFn_spec hX hexch s).1.norm.pow_const 2)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (hprod_nonneg ω)]
          have hs1 : ‖phiFn X μ s ω‖ ^ 2 ≤ 1 := by
            have := (phiFn_spec hX hexch s).2 ω; nlinarith [norm_nonneg (phiFn X μ s ω)]
          exact mul_le_one₀ (hW_le_one ω) (sq_nonneg _) hs1)
    have hs_int : Integrable (fun ω => ‖phiFn X μ s ω‖ ^ 2) μ :=
      Integrable.of_bound ((phiFn_spec hX hexch s).1.norm.pow_const 2).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := (phiFn_spec hX hexch s).2 ω; nlinarith [norm_nonneg (phiFn X μ s ω)])
    rw [Real.norm_of_nonneg (integral_nonneg hprod_nonneg)]
    calc ∫ ω, W ω * ‖phiFn X μ s ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ‖phiFn X μ s ω‖ ^ 2 ∂μ :=
          integral_mono hprod_int hs_int fun ω =>
            mul_le_of_le_one_left (sq_nonneg _) (hW_le_one ω)
      _ = Real.exp (-a * s ^ 2 / 2) := integral_norm_sq_phiFn hX hexch ha.le hdiff s
  -- Apply Hardy to νt at s = t
  have hhardy := hardy_measure_charFun ha hνt_le hcf_le t
  rw [hcf_νt t, hνt_mass] at hhardy
  have hE : ∫ ω, W ω ^ 2 ∂μ = (Real.exp (-a * t ^ 2 / 2)) ^ 2 := by
    have h1 : ((∫ ω, W ω ^ 2 ∂μ : ℝ) : ℂ) = (((Real.exp (-a * t ^ 2 / 2)) ^ 2 : ℝ) : ℂ) := by
      have hsqW : (fun ω => W ω * ‖phiFn X μ t ω‖ ^ 2) = fun ω => W ω ^ 2 := by
        ext ω; dsimp only [W]; ring
      rw [hsqW] at hhardy
      simpa only [sq, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat] using hhardy
    exact Complex.ofReal_injective h1
  -- Variance = 0
  set E : ℝ := Real.exp (-a * t ^ 2 / 2)
  have hW_mean : ∫ ω, W ω ∂μ = E := integral_norm_sq_phiFn hX hexch ha.le hdiff t
  have hW_sq_int : Integrable (fun ω => W ω ^ 2) μ :=
    Integrable.of_bound (hW_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hW_nonneg ω, hW_le_one ω])
  have hvar0 : ∫ ω, (W ω - E) ^ 2 ∂μ = 0 := by
    have hexp : (fun ω => (W ω - E) ^ 2) = fun ω => W ω ^ 2 - 2 * E * W ω + E ^ 2 := by
      ext ω; ring
    have hint1 : Integrable (fun ω => W ω ^ 2 - 2 * E * W ω) μ :=
      hW_sq_int.sub (hW_int.const_mul (2 * E))
    rw [hexp, integral_add hint1 (integrable_const _),
      integral_sub hW_sq_int (hW_int.const_mul (2 * E)),
      integral_const_mul, integral_const, hE, hW_mean]
    simp [E]
    ring
  have hvar_int : Integrable (fun ω => (W ω - E) ^ 2) μ :=
    ((hW_sq_int.sub (hW_int.const_mul (2 * E))).add (integrable_const (E ^ 2))).congr
      (ae_of_all _ fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hvar_int).mp hvar0
  filter_upwards [hae0] with ω hω
  simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
  exact sub_eq_zero.mp hω

end VarianceZero

-- ============================================================================
-- Section 5: Elementary Directing Probability Measure via Stieltjes CDF
-- ============================================================================

section DirectingMeasure

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

private noncomputable def indIic (q : ℚ) (x : ℝ) : ℝ :=
  (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) x

private lemma measurable_indIic (q : ℚ) : Measurable (indIic q) :=
  measurable_const.indicator measurableSet_Iic

private lemma indIic_nonneg (q : ℚ) (x : ℝ) : 0 ≤ indIic q x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma indIic_le_one (q : ℚ) (x : ℝ) : indIic q x ≤ 1 := by
  unfold indIic
  by_cases h : x ∈ Set.Iic (q : ℝ)
  · simp [h]
  · simp [h]

private noncomputable def cdfRat (X : ℕ → Ω → ℝ) (μ : Measure Ω) (q : ℚ) (ω : Ω) : ℝ :=
  (cesaroLim X μ (fun x => (indIic q x : ℂ)) ω).re

private lemma cdfRat_spec
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (q : ℚ) :
    Measurable (cdfRat X μ q) ∧ (∀ ω, cdfRat X μ q ω ≤ 1) ∧
      (∀ ω, -1 ≤ cdfRat X μ q ω) ∧
      (∀ᵐ ω ∂μ, 0 ≤ cdfRat X μ q ω) := by
  have hfc : Measurable (fun x : ℝ => (indIic q x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_indIic q)
  have hbc : ∀ x, ‖(indIic q x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg q x)]
    exact indIic_le_one q x
  obtain ⟨hm, hb, _⟩ := cesaroLim_spec hX hexch hfc zero_le_one hbc
  refine ⟨Complex.continuous_re.measurable.comp hm, fun ω => ?_, fun ω => ?_, ?_⟩
  · exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb ω))
  · have h1 := (Complex.abs_re_le_norm (cesaroLim X μ (fun x => (indIic q x : ℂ)) ω)).trans (hb ω)
    dsimp only [cdfRat]
    linarith [neg_abs_le (cesaroLim X μ (fun x => (indIic q x : ℂ)) ω).re]
  · exact cesaroLim_real_nonneg hX hexch (measurable_indIic q) zero_le_one
      (indIic_nonneg q) (indIic_le_one q)

private lemma cdfRat_mono_ae
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂) :
    ∀ᵐ ω ∂μ, cdfRat X μ q₁ ω ≤ cdfRat X μ q₂ ω := by
  have hdiff_nonneg : ∀ x : ℝ, 0 ≤ indIic q₂ x - indIic q₁ x := by
    intro x
    unfold indIic
    by_cases h1 : x ≤ (q₁ : ℝ)
    · have h2 : x ≤ (q₂ : ℝ) := h1.trans (Rat.cast_le.mpr hq)
      simp [Set.mem_Iic, h1, h2]
    · by_cases h2 : x ≤ (q₂ : ℝ) <;> simp [Set.mem_Iic, h1, h2]
  have hdiff_le : ∀ x : ℝ, indIic q₂ x - indIic q₁ x ≤ 1 := fun x => by
    linarith [indIic_le_one q₂ x, indIic_nonneg q₁ x]
  have hnn := cesaroLim_real_nonneg hX hexch (f := fun x => indIic q₂ x - indIic q₁ x)
    ((measurable_indIic q₂).sub (measurable_indIic q₁)) zero_le_one hdiff_nonneg hdiff_le
  have hneg := cesaroLim_const_mul hX hexch (-1 : ℂ) (f := fun x => (indIic q₁ x : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_indIic q₁)) zero_le_one
    (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg q₁ x)]; exact indIic_le_one q₁ x)
  have hadd := cesaroLim_add hX hexch
    (f₁ := fun x => (indIic q₂ x : ℂ))
    (f₂ := fun x => (-1 : ℂ) * (indIic q₁ x : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_indIic q₂))
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_indIic q₁)))
    zero_le_one
    (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg q₂ x)]; exact indIic_le_one q₂ x)
    (fun x => by
      rw [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (indIic_nonneg q₁ x)]
      exact indIic_le_one q₁ x)
  have heq : (fun x : ℝ => ((indIic q₂ x - indIic q₁ x : ℝ) : ℂ)) =
      fun x : ℝ => (indIic q₂ x : ℂ) + (-1 : ℂ) * (indIic q₁ x : ℂ) := by
    ext x; push_cast; ring
  rw [heq] at hnn
  filter_upwards [hnn, hadd, hneg] with ω h1 h2 h3
  have hre := congrArg Complex.re h2
  rw [add_re, h3, neg_mul, one_mul, neg_re] at hre
  dsimp only [cdfRat]
  linarith

private lemma integral_cdfRat
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (q : ℚ) :
    ∫ ω, cdfRat X μ q ω ∂μ = μ.real (X 0 ⁻¹' Set.Iic (q : ℝ)) := by
  have hfc : Measurable (fun x : ℝ => (indIic q x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_indIic q)
  have hbc : ∀ x, ‖(indIic q x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg q x)]
    exact indIic_le_one q x
  obtain ⟨hm, hb, _⟩ := cesaroLim_spec hX hexch hfc zero_le_one hbc
  have hint : Integrable (cesaroLim X μ (fun x => (indIic q x : ℂ))) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
  have h1 := Complex.reCLM.integral_comp_comm hint
  change ∫ ω, cdfRat X μ q ω ∂μ = (∫ ω, cesaroLim X μ (fun x => (indIic q x : ℂ)) ω ∂μ).re at h1
  rw [h1, integral_cesaroLim_eq hX hexch hfc zero_le_one hbc, integral_complex_ofReal,
    Complex.ofReal_re]
  have hind : (fun ω => indIic q (X 0 ω)) =
      fun ω => (X 0 ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) ω := by
    ext ω
    unfold indIic
    by_cases h : X 0 ω ∈ Set.Iic (q : ℝ) <;> simp [h]
  rw [hind, integral_indicator_one ((hX 0) measurableSet_Iic)]

omit [IsProbabilityMeasure μ] in
private lemma ae_tendsto_zero_of_antitone_integral
    {u : ℕ → Ω → ℝ} (hu_meas : ∀ n, Measurable (u n))
    (hu_int : ∀ n, Integrable (u n) μ)
    (hu_nonneg : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ u n ω)
    (hu_anti : ∀ᵐ ω ∂μ, Antitone (fun n => u n ω))
    (hu_tend : Tendsto (fun n => ∫ ω, u n ω ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 0) := by
  let L : Ω → ℝ := fun ω => ⨅ n : ℕ, max 0 (u n ω)
  have hL_meas : Measurable L := Measurable.iInf fun n => measurable_const.max (hu_meas n)
  have hL_nonneg : ∀ ω, 0 ≤ L ω := fun ω =>
    Real.iInf_nonneg fun n => le_max_left 0 (u n ω)
  have hL_le : ∀ n, ∀ᵐ ω ∂μ, L ω ≤ u n ω := by
    intro n
    filter_upwards [hu_nonneg] with ω hω
    calc L ω ≤ max 0 (u n ω) := ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact le_max_left _ _⟩ n
      _ = u n ω := max_eq_right (hω n)
  have hL_int : Integrable L μ := by
    refine Integrable.mono' (hu_int 0) hL_meas.aestronglyMeasurable ?_
    filter_upwards [hL_le 0] with ω hω
    rw [Real.norm_of_nonneg (hL_nonneg ω)]
    exact hω
  have hL_int_zero : ∫ ω, L ω ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg hL_nonneg)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hu_tend (Eventually.of_forall fun n => ?_)
    exact integral_mono_ae hL_int (hu_int n) (hL_le n)
  have hL_ae0 : L =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hL_nonneg hL_int).mp hL_int_zero
  filter_upwards [hu_nonneg, hu_anti, hL_ae0] with ω hnn hanti hL0
  have hEq : (⨅ n : ℕ, u n ω) = 0 := by
    have : (fun n : ℕ => max 0 (u n ω)) = fun n => u n ω := funext fun n => max_eq_right (hnn n)
    simpa [L, this] using hL0
  rw [← hEq]
  exact tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩

private def GoodCDF (X : ℕ → Ω → ℝ) (μ : Measure Ω) (ω : Ω) : Prop :=
  (∀ q : ℚ, 0 ≤ cdfRat X μ q ω ∧ cdfRat X μ q ω ≤ 1) ∧
  (∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → cdfRat X μ q₁ ω ≤ cdfRat X μ q₂ ω) ∧
  Tendsto (fun n : ℕ => cdfRat X μ (n : ℚ) ω) atTop (𝓝 1) ∧
  Tendsto (fun n : ℕ => cdfRat X μ (-(n : ℚ)) ω) atTop (𝓝 0) ∧
  (∀ q : ℚ, Tendsto (fun m : ℕ => cdfRat X μ (q + 1 / ((m : ℚ) + 1)) ω) atTop (𝓝 (cdfRat X μ q ω)))

private lemma goodCDF_ae
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω)) :
    ∀ᵐ ω ∂μ, GoodCDF X μ ω := by
  have hbounds : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 ≤ cdfRat X μ q ω ∧ cdfRat X μ q ω ≤ 1 := by
    rw [ae_all_iff]
    intro q
    filter_upwards [(cdfRat_spec hX hexch q).2.2.2] with ω h0
    exact ⟨h0, (cdfRat_spec hX hexch q).2.1 ω⟩
  have hmono : ∀ᵐ ω ∂μ, ∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → cdfRat X μ q₁ ω ≤ cdfRat X μ q₂ ω := by
    rw [ae_all_iff]
    intro q₁
    rw [ae_all_iff]
    intro q₂
    by_cases hq : q₁ ≤ q₂
    · filter_upwards [cdfRat_mono_ae hX hexch hq] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ h => absurd h hq
  have hcdf_int : ∀ q : ℚ, Integrable (cdfRat X μ q) μ := fun q =>
    Integrable.of_bound (cdfRat_spec hX hexch q).1.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(cdfRat_spec hX hexch q).2.2.1 ω, (cdfRat_spec hX hexch q).2.1 ω⟩)
  -- Top limit: cdfRat n → 1
  have htop : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => cdfRat X μ (n : ℚ) ω) atTop (𝓝 1) := by
    have hu : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => 1 - cdfRat X μ (n : ℚ) ω) atTop (𝓝 0) := by
      refine ae_tendsto_zero_of_antitone_integral
        (fun n => measurable_const.sub (cdfRat_spec hX hexch (n : ℚ)).1)
        (fun n => (integrable_const 1).sub (hcdf_int (n : ℚ)))
        (ae_of_all _ fun ω n => sub_nonneg.mpr ((cdfRat_spec hX hexch (n : ℚ)).2.1 ω))
        ?_ ?_
      · filter_upwards [hmono] with ω hω m n hmn
        have : (m : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hmn
        linarith [hω (m : ℚ) (n : ℚ) this]
      · have hint_eq : ∀ n : ℕ, ∫ ω, (1 - cdfRat X μ (n : ℚ) ω) ∂μ =
            μ.real (X 0 ⁻¹' Set.Ioi (n : ℝ)) := by
          intro n
          rw [integral_sub (integrable_const 1) (hcdf_int (n : ℚ)), integral_const,
            integral_cdfRat hX hexch (n : ℚ)]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
            Rat.cast_natCast]
          have hcompl : (X 0 ⁻¹' Set.Ioi (n : ℝ)) = (X 0 ⁻¹' Set.Iic (n : ℝ))ᶜ := by
            ext ω; simp
          rw [hcompl, measure_compl ((hX 0) measurableSet_Iic) (measure_ne_top μ _),
            measure_univ, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
            ENNReal.toReal_one]
        simp_rw [hint_eq]
        have hanti_set : Antitone (fun n : ℕ => X 0 ⁻¹' Set.Ioi (n : ℝ)) := by
          intro m n hmn ω hω
          simp only [Set.mem_preimage, Set.mem_Ioi] at hω ⊢
          exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω
        have hinter : (⋂ n : ℕ, X 0 ⁻¹' Set.Ioi (n : ℝ)) = ∅ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
            iff_false, not_forall, not_lt]
          exact exists_nat_ge (X 0 ω)
        have hmeas_tend := tendsto_measure_iInter_atTop (μ := μ)
          (fun n => ((hX 0) measurableSet_Ioi).nullMeasurableSet) hanti_set
          ⟨0, measure_ne_top μ _⟩
        rw [hinter, measure_empty] at hmeas_tend
        have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
        rw [ENNReal.toReal_zero] at hreal
        exact hreal
    filter_upwards [hu] with ω hω
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hω
    simpa using h1
  -- Bottom limit: cdfRat (-n) → 0
  have hbot : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => cdfRat X μ (-(n : ℚ)) ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_antitone_integral
      (fun n => (cdfRat_spec hX hexch (-(n : ℚ))).1)
      (fun n => hcdf_int (-(n : ℚ)))
      ?_ ?_ ?_
    · filter_upwards [hbounds] with ω hω n
      exact (hω (-(n : ℚ))).1
    · filter_upwards [hmono] with ω hω m n hmn
      have : -(n : ℚ) ≤ -(m : ℚ) := neg_le_neg (Nat.cast_le.mpr hmn)
      exact hω (-(n : ℚ)) (-(m : ℚ)) this
    · have hint_eq : ∀ n : ℕ, ∫ ω, cdfRat X μ (-(n : ℚ)) ω ∂μ =
          μ.real (X 0 ⁻¹' Set.Iic (-(n : ℝ))) := fun n => by
        simpa using integral_cdfRat hX hexch (-(n : ℚ))
      simp_rw [hint_eq]
      have hanti_set : Antitone (fun n : ℕ => X 0 ⁻¹' Set.Iic (-(n : ℝ))) := by
        intro m n hmn ω hω
        have hle : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (Nat.cast_le.mpr hmn)
        exact le_trans (Set.mem_Iic.mp hω) hle
      have hinter : (⋂ n : ℕ, X 0 ⁻¹' Set.Iic (-(n : ℝ))) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_forall, not_le]
        obtain ⟨n, hn⟩ := exists_nat_gt (-X 0 ω)
        exact ⟨n, by linarith⟩
      have hmeas_tend := tendsto_measure_iInter_atTop (μ := μ)
        (fun n => ((hX 0) measurableSet_Iic).nullMeasurableSet) hanti_set
        ⟨0, measure_ne_top μ _⟩
      rw [hinter, measure_empty] at hmeas_tend
      have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
      rw [ENNReal.toReal_zero] at hreal
      exact hreal
  -- Right continuity at every rational q
  have hright : ∀ᵐ ω ∂μ, ∀ q : ℚ,
      Tendsto (fun m : ℕ => cdfRat X μ (q + 1 / ((m : ℚ) + 1)) ω) atTop (𝓝 (cdfRat X μ q ω)) := by
    rw [ae_all_iff]
    intro q
    have hu : ∀ᵐ ω ∂μ,
        Tendsto (fun m : ℕ => cdfRat X μ (q + 1 / ((m : ℚ) + 1)) ω - cdfRat X μ q ω) atTop (𝓝 0) := by
      refine ae_tendsto_zero_of_antitone_integral
        (fun m => (cdfRat_spec hX hexch _).1.sub (cdfRat_spec hX hexch q).1)
        (fun m => (hcdf_int _).sub (hcdf_int q))
        ?_ ?_ ?_
      · filter_upwards [hmono] with ω hω m
        have hqle : q ≤ q + 1 / ((m : ℚ) + 1) := by
          have : (0 : ℚ) ≤ 1 / ((m : ℚ) + 1) := by positivity
          linarith
        exact sub_nonneg.mpr (hω q _ hqle)
      · filter_upwards [hmono] with ω hω m n hmn
        have hle : q + 1 / ((n : ℚ) + 1) ≤ q + 1 / ((m : ℚ) + 1) := by
          have hm_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
          have hmn' : (m : ℚ) + 1 ≤ (n : ℚ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
          have hdiv : 1 / ((n : ℚ) + 1) ≤ 1 / ((m : ℚ) + 1) :=
            one_div_le_one_div_of_le hm_pos hmn'
          linarith
        exact sub_le_sub_right (hω _ _ hle) _
      · have hint_eq : ∀ m : ℕ,
            ∫ ω, (cdfRat X μ (q + 1 / ((m : ℚ) + 1)) ω - cdfRat X μ q ω) ∂μ =
              μ.real (X 0 ⁻¹' Set.Ioc (q : ℝ) ((q : ℝ) + 1 / ((m : ℝ) + 1))) := by
          intro m
          rw [integral_sub (hcdf_int _) (hcdf_int q), integral_cdfRat hX hexch _,
            integral_cdfRat hX hexch q]
          have hsub : X 0 ⁻¹' Set.Iic (q : ℝ) ⊆
              X 0 ⁻¹' Set.Iic (((q + 1 / ((m : ℚ) + 1) : ℚ) : ℝ)) := by
            intro ω hω
            have hqle : (q : ℝ) ≤ ((q + 1 / ((m : ℚ) + 1) : ℚ) : ℝ) := by
              push_cast
              have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
              linarith
            exact le_trans (Set.mem_Iic.mp hω) hqle
          have hsdiff : X 0 ⁻¹' Set.Ioc (q : ℝ) ((q : ℝ) + 1 / ((m : ℝ) + 1)) =
              (X 0 ⁻¹' Set.Iic (((q + 1 / ((m : ℚ) + 1) : ℚ) : ℝ))) \
                (X 0 ⁻¹' Set.Iic (q : ℝ)) := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]
            push_cast
            exact and_comm
          rw [hsdiff, Measure.real, Measure.real, Measure.real,
            measure_sdiff hsub ((hX 0) measurableSet_Iic).nullMeasurableSet (measure_ne_top μ _),
            ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
        simp_rw [hint_eq]
        have hanti_set : Antitone (fun m : ℕ =>
            X 0 ⁻¹' Set.Ioc (q : ℝ) ((q : ℝ) + 1 / ((m : ℝ) + 1))) := by
          intro m n hmn ω hω
          have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          exact ⟨hω.1, by linarith [hω.2]⟩
        have hinter : (⋂ m : ℕ, X 0 ⁻¹' Set.Ioc (q : ℝ) ((q : ℝ) + 1 / ((m : ℝ) + 1))) = ∅ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_forall]
          by_cases hgt : (q : ℝ) < X 0 ω
          · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (X 0 ω - (q : ℝ)))
            refine ⟨m, fun h => ?_⟩
            have hdpos : 0 < X 0 ω - (q : ℝ) := sub_pos.mpr hgt
            have h1 : 1 / ((m : ℝ) + 1) < X 0 ω - (q : ℝ) := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hdpos).mp hm
              nlinarith
            linarith [h.2]
          · exact ⟨0, fun h => hgt h.1⟩
        have hmeas_tend := tendsto_measure_iInter_atTop (μ := μ)
          (fun m => ((hX 0) measurableSet_Ioc).nullMeasurableSet) hanti_set
          ⟨0, measure_ne_top μ _⟩
        rw [hinter, measure_empty] at hmeas_tend
        have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
        rw [ENNReal.toReal_zero] at hreal
        exact hreal
    filter_upwards [hu] with ω hω
    have h1 := hω.add (tendsto_const_nhds (x := cdfRat X μ q ω))
    simpa using h1
  filter_upwards [hbounds, hmono, htop, hbot, hright] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private noncomputable def rawCDF (X : ℕ → Ω → ℝ) (μ : Measure Ω) (ω : Ω) (x : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = cdfRat X μ q ω }

omit [IsProbabilityMeasure μ] in
private lemma rawCDF_nonempty (ω : Ω) (x : ℝ) :
    { y : ℝ | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = cdfRat X μ q ω }.Nonempty :=
  ⟨cdfRat X μ (⌊x⌋ : ℚ) ω, (⌊x⌋ : ℚ), by simpa using Int.floor_le x, rfl⟩

omit [IsProbabilityMeasure μ] in
private lemma rawCDF_bddAbove {ω : Ω} (hω : GoodCDF X μ ω) (x : ℝ) :
    BddAbove { y : ℝ | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = cdfRat X μ q ω } :=
  ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hω.1 q).2⟩

omit [IsProbabilityMeasure μ] in
private lemma rawCDF_mono {ω : Ω} (hω : GoodCDF X μ ω) : Monotone (rawCDF X μ ω) := by
  intro x y hxy
  exact csSup_le_csSup (rawCDF_bddAbove hω y) (rawCDF_nonempty ω x)
    (fun z ⟨q, hqx, hz⟩ => ⟨q, hqx.trans hxy, hz⟩)

omit [IsProbabilityMeasure μ] in
private lemma rawCDF_rat {ω : Ω} (hω : GoodCDF X μ ω) (q : ℚ) :
    rawCDF X μ ω (q : ℝ) = cdfRat X μ q ω := by
  apply le_antisymm
  · refine csSup_le (rawCDF_nonempty ω (q : ℝ)) ?_
    rintro _ ⟨q', hq', rfl⟩
    exact hω.2.1 q' q (Rat.cast_le.mp hq')
  · exact le_csSup (rawCDF_bddAbove hω (q : ℝ)) ⟨q, le_rfl, rfl⟩

omit [IsProbabilityMeasure μ] in
private lemma rawCDF_bounds {ω : Ω} (hω : GoodCDF X μ ω) (x : ℝ) :
    0 ≤ rawCDF X μ ω x ∧ rawCDF X μ ω x ≤ 1 := by
  constructor
  · obtain ⟨y, q, hqx, rfl⟩ := rawCDF_nonempty (X := X) (μ := μ) ω x
    exact le_trans (hω.1 q).1 (le_csSup (rawCDF_bddAbove hω x) ⟨q, hqx, rfl⟩)
  · exact csSup_le (rawCDF_nonempty ω x) (by rintro _ ⟨q, _, rfl⟩; exact (hω.1 q).2)

private noncomputable def stieltjesOf (X : ℕ → Ω → ℝ) (μ : Measure Ω) (ω : Ω)
    (hω : GoodCDF X μ ω) : StieltjesFunction ℝ :=
  (rawCDF_mono hω).stieltjesFunction

omit [IsProbabilityMeasure μ] in
private lemma stieltjesOf_rat {ω : Ω} (hω : GoodCDF X μ ω) (q : ℚ) :
    stieltjesOf X μ ω hω (q : ℝ) = cdfRat X μ q ω := by
  have hmono := rawCDF_mono hω
  have hrlim : Tendsto (rawCDF X μ ω) (𝓝[>] (q : ℝ)) (𝓝 (stieltjesOf X μ ω hω (q : ℝ))) :=
    hmono.tendsto_rightLim (q : ℝ)
  have hseq_tend : Tendsto (fun m : ℕ => ((q + 1 / ((m : ℚ) + 1) : ℚ) : ℝ))
      atTop (𝓝[>] (q : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simp_rw [one_div]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := (tendsto_const_nhds (x := (q : ℝ))).add hinv
      simpa using h1
    · simp only [Set.mem_Ioi, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have ht1 := hrlim.comp hseq_tend
  have ht2 : Tendsto (fun m : ℕ => rawCDF X μ ω ((q + 1 / ((m : ℚ) + 1) : ℚ) : ℝ))
      atTop (𝓝 (cdfRat X μ q ω)) := by
    simp_rw [rawCDF_rat hω]
    exact hω.2.2.2.2 q
  exact tendsto_nhds_unique ht1 ht2

omit [IsProbabilityMeasure μ] in
private lemma stieltjesOf_tendsto_atTop {ω : Ω} (hω : GoodCDF X μ ω) :
    Tendsto (stieltjesOf X μ ω hω) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω.2.2.1) ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hle1 : stieltjesOf X μ ω hω x ≤ 1 := by
    have h1 : stieltjesOf X μ ω hω x ≤ rawCDF X μ ω (x + 1) :=
      (rawCDF_mono hω).rightLim_le (by linarith)
    exact h1.trans (rawCDF_bounds hω (x + 1)).2
  have hgeN : cdfRat X μ (N : ℚ) ω ≤ stieltjesOf X μ ω hω x := by
    rw [← stieltjesOf_rat hω (N : ℚ)]
    exact (stieltjesOf X μ ω hω).mono (by simpa using hx)
  have hdistN : |cdfRat X μ (N : ℚ) ω - 1| < ε := by
    simpa [Real.dist_eq] using hN N le_rfl
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hdistN
  constructor <;> linarith

omit [IsProbabilityMeasure μ] in
private lemma stieltjesOf_tendsto_atBot {ω : Ω} (hω : GoodCDF X μ ω) :
    Tendsto (stieltjesOf X μ ω hω) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω.2.2.2.1) ε hε
  refine ⟨-(N : ℝ), fun x hx => ?_⟩
  have hge0 : 0 ≤ stieltjesOf X μ ω hω x := by
    have h1 : rawCDF X μ ω x ≤ stieltjesOf X μ ω hω x :=
      (rawCDF_mono hω).le_rightLim le_rfl
    exact (rawCDF_bounds hω x).1.trans h1
  have hleN : stieltjesOf X μ ω hω x ≤ cdfRat X μ (-(N : ℚ)) ω := by
    rw [← stieltjesOf_rat hω (-(N : ℚ))]
    exact (stieltjesOf X μ ω hω).mono (by simpa using hx)
  have hdistN : |cdfRat X μ (-(N : ℚ)) ω - 0| < ε := by
    simpa [Real.dist_eq] using hN N le_rfl
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hdistN
  constructor <;> linarith

private noncomputable def directingMeasure (X : ℕ → Ω → ℝ) (μ : Measure Ω) (ω : Ω) : Measure ℝ :=
  open Classical in
  if h : GoodCDF X μ ω then (stieltjesOf X μ ω h).measure else Measure.dirac 0

omit [IsProbabilityMeasure μ] in
private lemma isProbabilityMeasure_directingMeasure (ω : Ω) :
    IsProbabilityMeasure (directingMeasure X μ ω) := by
  unfold directingMeasure
  split_ifs with h
  · exact (stieltjesOf X μ ω h).isProbabilityMeasure
      (stieltjesOf_tendsto_atBot h) (stieltjesOf_tendsto_atTop h)
  · infer_instance

omit [IsProbabilityMeasure μ] in
private lemma directingMeasure_Ioc {ω : Ω} (hω : GoodCDF X μ ω) (q₁ q₂ : ℚ) :
    directingMeasure X μ ω (Set.Ioc (q₁ : ℝ) (q₂ : ℝ)) =
      ENNReal.ofReal (cdfRat X μ q₂ ω - cdfRat X μ q₁ ω) := by
  unfold directingMeasure
  rw [dif_pos hω, (stieltjesOf X μ ω hω).measure_Ioc, stieltjesOf_rat hω q₂, stieltjesOf_rat hω q₁]

omit [IsProbabilityMeasure μ] in
private lemma directingMeasure_Iic {ω : Ω} (hω : GoodCDF X μ ω) (q : ℚ) :
    directingMeasure X μ ω (Set.Iic (q : ℝ)) = ENNReal.ofReal (cdfRat X μ q ω) := by
  unfold directingMeasure
  rw [dif_pos hω, (stieltjesOf X μ ω hω).measure_Iic (stieltjesOf_tendsto_atBot hω),
    stieltjesOf_rat hω q, sub_zero]

omit [IsProbabilityMeasure μ] in
private lemma directingMeasure_Ioi {ω : Ω} (hω : GoodCDF X μ ω) (q : ℚ) :
    directingMeasure X μ ω (Set.Ioi (q : ℝ)) = ENNReal.ofReal (1 - cdfRat X μ q ω) := by
  unfold directingMeasure
  rw [dif_pos hω, (stieltjesOf X μ ω hω).measure_Ioi (stieltjesOf_tendsto_atTop hω),
    stieltjesOf_rat hω q]

private lemma norm_cexp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ^ 2 ≤ θ ^ 2 := by
    have h1 : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ^ 2 =
        (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    have h2 : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        have h2t : 2 * (θ / 2) = θ := by ring
        rw [h2t] at this
        linarith
      nlinarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsinsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      simpa [sq_abs] using h3
    rw [h1, h2]
    linarith
  have hsq' : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * I) - 1), abs_nonneg θ]

private lemma norm_cexp_I_sub_cexp_I_le (t x y : ℝ) :
    ‖Complex.exp ((t : ℂ) * (x : ℂ) * I) - Complex.exp ((t : ℂ) * (y : ℂ) * I)‖ ≤
      |t| * |x - y| := by
  have hfac : Complex.exp ((t : ℂ) * (x : ℂ) * I) - Complex.exp ((t : ℂ) * (y : ℂ) * I) =
      Complex.exp ((t : ℂ) * (y : ℂ) * I) *
        (Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, norm_cexp_mul_I, one_mul]
  simpa [abs_mul] using norm_cexp_I_sub_one_le (t * (x - y))

private lemma charFun_directingMeasure_ae_eq_phiFn
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    (t : ℝ) :
    (fun ω => charFun (directingMeasure X μ ω) t) =ᵐ[μ] phiFn X μ t := by
  -- For fixed M ≥ 1, K ≥ 1, prove error bound a.e.
  have hstep : ∀ M K : ℕ, 1 ≤ M → 1 ≤ K →
      ∀ᵐ ω ∂μ, ‖charFun (directingMeasure X μ ω) t - phiFn X μ t ω‖ ≤
        2 * (|t| / (K : ℝ)) + 4 * cdfRat X μ (-(M : ℚ)) ω +
          4 * (1 - cdfRat X μ (M : ℚ) ω) := by
    intro M K hM hK
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    set L : ℕ := 2 * M * K
    let qL : Fin L → ℚ := fun j => -(M : ℚ) + (j.val : ℚ) / (K : ℚ)
    let qR : Fin L → ℚ := fun j => -(M : ℚ) + ((j.val + 1 : ℕ) : ℚ) / (K : ℚ)
    have hq_le : ∀ j : Fin L, qL j ≤ qR j := fun j => by
      dsimp only [qL, qR]
      have h1 : (j.val : ℚ) ≤ ((j.val + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ j.val
      have hK_q : (0 : ℚ) < K := by exact_mod_cast hK
      linarith [div_le_div_of_nonneg_right h1 hK_q.le]
    let indIoc : Fin L → ℝ → ℝ := fun j x =>
      (Set.Ioc (qL j : ℝ) (qR j : ℝ)).indicator (1 : ℝ → ℝ) x
    have hindIoc_eq : ∀ j x, indIoc j x = indIic (qR j) x - indIic (qL j) x := by
      intro j x
      unfold indIoc indIic
      have hle : (qL j : ℝ) ≤ (qR j : ℝ) := Rat.cast_le.mpr (hq_le j)
      by_cases h1 : x ≤ (qL j : ℝ)
      · have h2 : x ≤ (qR j : ℝ) := h1.trans hle
        simp [Set.mem_Ioc, Set.mem_Iic, h1, h2]
      · by_cases h2 : x ≤ (qR j : ℝ)
        · have hlt : (qL j : ℝ) < x := lt_of_not_ge h1
          simp [Set.mem_Ioc, Set.mem_Iic, h1, h2, hlt]
        · simp [Set.mem_Ioc, Set.mem_Iic, h1, h2]
    let sFn : ℝ → ℂ := fun x =>
      ∑ j : Fin L, Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) * (indIoc j x : ℂ)
    have hsFn_meas : Measurable sFn :=
      Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.indicator measurableSet_Ioc))
    let errFn : ℝ → ℝ := fun x =>
      |t| / (K : ℝ) + 2 * indIic (-(M : ℚ)) x + 2 * (1 - indIic (M : ℚ) x)
    have herr_meas : Measurable errFn :=
      (measurable_const.add (measurable_const.mul (measurable_indIic (-(M : ℚ))))).add
        (measurable_const.mul (measurable_const.sub (measurable_indIic (M : ℚ))))
    have herr_bdd : ∀ x : ℝ, errFn x ≤ |t| / (K : ℝ) + 4 := fun x => by
      dsimp only [errFn]
      linarith [indIic_le_one (-(M : ℚ)) x, indIic_nonneg (M : ℚ) x]
    have hpt_err : ∀ x : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * I) - sFn x‖ ≤ errFn x := by
      intro x
      have hq_bounds : ∀ j : Fin L, -(M : ℝ) ≤ (qL j : ℝ) ∧ (qR j : ℝ) ≤ (M : ℝ) := by
        intro j
        constructor
        · simp only [qL, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div]
          have : (0 : ℝ) ≤ (j.val : ℝ) / (K : ℝ) := by positivity
          linarith
        · simp only [qR, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div]
          have hjL : j.val + 1 ≤ L := j.isLt
          have h1 : ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 2 * (M : ℝ) := by
            rw [div_le_iff₀ hK_pos]
            have h2 : ((j.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
            simp only [L, Nat.cast_mul, Nat.cast_ofNat] at h2
            linarith
          linarith
      by_cases hlow : x ≤ -(M : ℝ)
      · have hs0 : sFn x = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : x ∉ Set.Ioc (qL j : ℝ) (qR j : ℝ) := fun h => by
            linarith [(hq_bounds j).1, h.1]
          simp [indIoc, hnot]
        rw [hs0, sub_zero, norm_cexp_mul_I]
        have hi1 : indIic (-(M : ℚ)) x = 1 := by simp [indIic, hlow]
        have hi2 : 0 ≤ 1 - indIic (M : ℚ) x := sub_nonneg.mpr (indIic_le_one _ _)
        have htk : 0 ≤ |t| / (K : ℝ) := by positivity
        dsimp only [errFn]; linarith
      · by_cases hhigh : (M : ℝ) < x
        · have hs0 : sFn x = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hnot : x ∉ Set.Ioc (qL j : ℝ) (qR j : ℝ) := fun h => by
              linarith [(hq_bounds j).2, h.2]
            simp [indIoc, hnot]
          rw [hs0, sub_zero, norm_cexp_mul_I]
          have hi1 : 0 ≤ indIic (-(M : ℚ)) x := indIic_nonneg _ _
          have hi2 : indIic (M : ℚ) x = 0 := by
            have : ¬ x ≤ (M : ℝ) := not_le.mpr hhigh
            simp [indIic, this]
          have htk : 0 ≤ |t| / (K : ℝ) := by positivity
          dsimp only [errFn]; linarith
        · push Not at hlow hhigh
          -- -(M : ℝ) < x ≤ (M : ℝ): locate unique cell j₀
          set y : ℝ := (x + (M : ℝ)) * (K : ℝ)
          have hy_pos : 0 < y := mul_pos (by linarith) hK_pos
          have hy_le : y ≤ (L : ℝ) := by
            simp only [y, L, Nat.cast_mul, Nat.cast_ofNat]
            nlinarith
          set m_ceil : ℕ := ⌈y⌉₊
          have hm_pos : 1 ≤ m_ceil := Nat.one_le_iff_ne_zero.mpr (by
            intro h0
            have hceil : y ≤ (m_ceil : ℝ) := Nat.le_ceil y
            rw [h0, Nat.cast_zero] at hceil
            linarith)
          have hm_le_L : m_ceil ≤ L := Nat.ceil_le.mpr hy_le
          set j₀ : Fin L := ⟨m_ceil - 1, by omega⟩
          have hj₀_mem : x ∈ Set.Ioc (qL j₀ : ℝ) (qR j₀ : ℝ) := by
            have hlt_y : ((m_ceil - 1 : ℕ) : ℝ) < y := by
              have h1 : m_ceil - 1 < m_ceil := by omega
              exact (Nat.lt_ceil).mp h1
            have hle_y : y ≤ (m_ceil : ℝ) := Nat.le_ceil y
            have hm_cast : ((j₀.val + 1 : ℕ) : ℝ) = (m_ceil : ℝ) := by
              simp only [j₀]; exact_mod_cast Nat.sub_add_cancel hm_pos
            constructor
            · simp only [qL, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div]
              have h1 : (j₀.val : ℝ) / (K : ℝ) < x + (M : ℝ) := by
                rw [div_lt_iff₀ hK_pos]; exact hlt_y
              linarith
            · simp only [qR, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div, hm_cast]
              have h1 : x + (M : ℝ) ≤ (m_ceil : ℝ) / (K : ℝ) := by
                rw [le_div_iff₀ hK_pos]; exact hle_y
              linarith
          have hs_eq : sFn x = Complex.exp ((t : ℂ) * ((qL j₀ : ℝ) : ℂ) * I) := by
            have honly : ∀ j : Fin L, j ≠ j₀ → x ∉ Set.Ioc (qL j : ℝ) (qR j : ℝ) := by
              intro j hne hmem
              have hj_lt_or : j.val < j₀.val ∨ j₀.val < j.val :=
                lt_or_gt_of_ne (fun h => hne (Fin.ext h))
              rcases hj_lt_or with hlt | hgt
              · have hstep_le : j.val + 1 ≤ j₀.val := hlt
                have hqle : (qR j : ℝ) ≤ (qL j₀ : ℝ) := by
                  simp only [qR, qL, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div]
                  have : ((j.val + 1 : ℕ) : ℝ) ≤ (j₀.val : ℝ) := by exact_mod_cast hstep_le
                  linarith [div_le_div_of_nonneg_right this hK_pos.le]
                linarith [hmem.2, hj₀_mem.1]
              · have hstep_le : j₀.val + 1 ≤ j.val := hgt
                have hqle : (qR j₀ : ℝ) ≤ (qL j : ℝ) := by
                  simp only [qR, qL, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div]
                  have : ((j₀.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hstep_le
                  linarith [div_le_div_of_nonneg_right this hK_pos.le]
                linarith [hmem.1, hj₀_mem.2]
            dsimp only [sFn]
            rw [Finset.sum_eq_single j₀]
            · simp [indIoc, hj₀_mem]
            · intro j _ hne
              simp [indIoc, honly j hne]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hs_eq]
          have hdist : |x - (qL j₀ : ℝ)| ≤ 1 / (K : ℝ) := by
            have hdiff : (qR j₀ : ℝ) - (qL j₀ : ℝ) = 1 / (K : ℝ) := by
              simp only [qR, qL, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast, Rat.cast_div,
                Nat.cast_add, Nat.cast_one]
              field_simp
              ring
            rw [abs_of_nonneg (sub_nonneg.mpr hj₀_mem.1.le)]
            linarith [hj₀_mem.2]
          have h1 : ‖Complex.exp ((t : ℂ) * (x : ℂ) * I) -
              Complex.exp ((t : ℂ) * ((qL j₀ : ℝ) : ℂ) * I)‖ ≤ |t| / (K : ℝ) := by
            calc ‖Complex.exp ((t : ℂ) * (x : ℂ) * I) -
                  Complex.exp ((t : ℂ) * ((qL j₀ : ℝ) : ℂ) * I)‖
                ≤ |t| * |x - (qL j₀ : ℝ)| := norm_cexp_I_sub_cexp_I_le t x (qL j₀)
              _ ≤ |t| * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hdist (abs_nonneg t)
              _ = |t| / (K : ℝ) := by ring
          have hi1 : 0 ≤ indIic (-(M : ℚ)) x := indIic_nonneg _ _
          have hi2 : 0 ≤ 1 - indIic (M : ℚ) x := sub_nonneg.mpr (indIic_le_one _ _)
          dsimp only [errFn]; linarith
    -- Cesaro limit of sFn equals ∑ j, cexp(...) * (cdfRat qR - cdfRat qL) a.e.
    have hces_sFn : cesaroLim X μ sFn =ᵐ[μ] fun ω =>
        ∑ j : Fin L, Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) *
          ((cdfRat X μ (qR j) ω - cdfRat X μ (qL j) ω : ℝ) : ℂ) := by
      have hterm : ∀ j : Fin L,
          cesaroLim X μ (fun x => Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) * (indIoc j x : ℂ))
            =ᵐ[μ] fun ω => Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) *
              ((cdfRat X μ (qR j) ω - cdfRat X μ (qL j) ω : ℝ) : ℂ) := by
        intro j
        have himR := cesaroLim_real_im_zero hX hexch (measurable_indIic (qR j)) zero_le_one
          (fun x => by rw [abs_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
        have himL := cesaroLim_real_im_zero hX hexch (measurable_indIic (qL j)) zero_le_one
          (fun x => by rw [abs_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
        have hmul := cesaroLim_const_mul hX hexch
          (Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I))
          (f := fun x : ℝ => (indIoc j x : ℂ))
          (Complex.continuous_ofReal.measurable.comp (measurable_const.indicator measurableSet_Ioc))
          zero_le_one (fun x => by
            rw [Complex.norm_real]
            by_cases hx : x ∈ Set.Ioc (qL j : ℝ) (qR j : ℝ) <;> simp [indIoc, hx])
        have hneg := cesaroLim_const_mul hX hexch (-1 : ℂ)
          (f := fun x : ℝ => (indIic (qL j) x : ℂ))
          (Complex.continuous_ofReal.measurable.comp (measurable_indIic (qL j))) zero_le_one
          (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
        have hadd := cesaroLim_add hX hexch
          (f₁ := fun x : ℝ => (indIic (qR j) x : ℂ))
          (f₂ := fun x : ℝ => (-1 : ℂ) * (indIic (qL j) x : ℂ))
          (Complex.continuous_ofReal.measurable.comp (measurable_indIic (qR j)))
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_indIic (qL j))))
          zero_le_one
          (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
          (fun x => by
            rw [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (indIic_nonneg _ _)]
            exact indIic_le_one _ _)
        have heq_ioc : (fun x : ℝ => (indIoc j x : ℂ)) =
            fun x : ℝ => (indIic (qR j) x : ℂ) + (-1 : ℂ) * (indIic (qL j) x : ℂ) := by
          ext x; rw [hindIoc_eq]; push_cast; ring
        filter_upwards [hmul, hadd, hneg, himR, himL] with ω h1 h2 h3 h4 h5
        have h_ioc_val : cesaroLim X μ (fun x => (indIoc j x : ℂ)) ω =
            ((cdfRat X μ (qR j) ω - cdfRat X μ (qL j) ω : ℝ) : ℂ) := by
          rw [heq_ioc, h2, h3]
          apply Complex.ext
          · simp [cdfRat, sub_eq_add_neg]
          · simp only [add_im, neg_mul, one_mul, neg_im, Complex.ofReal_im]
            simp only [Pi.zero_apply] at h4 h5
            linarith
        exact h1.trans (congrArg _ h_ioc_val)
      have hsum := cesaroLim_finset_sum hX hexch Finset.univ
        (fun j : Fin L => fun x : ℝ =>
          Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) * (indIoc j x : ℂ))
        (fun j _ => measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.indicator measurableSet_Ioc)))
        zero_le_one (fun j _ x => by
          rw [norm_mul, norm_cexp_mul_I, one_mul, Complex.norm_real]
          by_cases hx : x ∈ Set.Ioc (qL j : ℝ) (qR j : ℝ) <;> simp [indIoc, hx])
      have hall : ∀ᵐ ω ∂μ, ∀ j : Fin L,
          cesaroLim X μ (fun x => Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) * (indIoc j x : ℂ)) ω =
            Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) *
              ((cdfRat X μ (qR j) ω - cdfRat X μ (qL j) ω : ℝ) : ℂ) :=
        ae_all_iff.mpr hterm
      filter_upwards [hsum, hall] with ω hs ha
      dsimp only [sFn]
      rw [hs]
      exact Finset.sum_congr rfl fun j _ => ha j
    -- Cesaro limit of errFn equals |t|/K + 2*cdfRat(-M) + 2*(1 - cdfRat(M)) a.e.
    have hces_err : (fun ω => (cesaroLim X μ (fun x => (errFn x : ℂ)) ω).re) =ᵐ[μ]
        fun ω => |t| / (K : ℝ) + 2 * cdfRat X μ (-(M : ℚ)) ω +
          2 * (1 - cdfRat X μ (M : ℚ) ω) := by
      have hc1 := cesaroLim_const hX hexch ((|t| / (K : ℝ) : ℝ) : ℂ)
      have hc2 := cesaroLim_const hX hexch (2 : ℂ)
      have hm1 := cesaroLim_const_mul hX hexch (2 : ℂ)
        (f := fun x : ℝ => (indIic (-(M : ℚ)) x : ℂ))
        (Complex.continuous_ofReal.measurable.comp (measurable_indIic (-(M : ℚ)))) zero_le_one
        (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
      have hm2 := cesaroLim_const_mul hX hexch (-2 : ℂ)
        (f := fun x : ℝ => (indIic (M : ℚ) x : ℂ))
        (Complex.continuous_ofReal.measurable.comp (measurable_indIic (M : ℚ))) zero_le_one
        (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
      set B : ℝ := max (|t| / (K : ℝ)) 2
      have hB : 0 ≤ B := le_trans (by norm_num) (le_max_right _ _)
      have hadd1 := cesaroLim_add hX hexch
        (f₁ := fun _ => ((|t| / (K : ℝ) : ℝ) : ℂ))
        (f₂ := fun x => (2 : ℂ) * (indIic (-(M : ℚ)) x : ℂ))
        measurable_const
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_indIic _)))
        hB
        (fun _ => by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact le_max_left _ _)
        (fun x => by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg (indIic_nonneg _ _)]
          exact (mul_le_of_le_one_right zero_le_two (indIic_le_one _ _)).trans (le_max_right _ _))
      have hadd2 := cesaroLim_add hX hexch
        (f₁ := fun _ => (2 : ℂ))
        (f₂ := fun x => (-2 : ℂ) * (indIic (M : ℚ) x : ℂ))
        measurable_const
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_indIic _)))
        (by norm_num : (0 : ℝ) ≤ 2)
        (fun _ => by simp)
        (fun x => by
          rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg (indIic_nonneg _ _)]
          exact mul_le_of_le_one_right zero_le_two (indIic_le_one _ _))
      have hadd3 := cesaroLim_add hX hexch
        (f₁ := fun x => ((|t| / (K : ℝ) : ℝ) : ℂ) + (2 : ℂ) * (indIic (-(M : ℚ)) x : ℂ))
        (f₂ := fun x => (2 : ℂ) + (-2 : ℂ) * (indIic (M : ℚ) x : ℂ))
        (measurable_const.add (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_indIic _))))
        (measurable_const.add (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_indIic _))))
        (by positivity : (0 : ℝ) ≤ B + B + 4)
        (fun x => (norm_add_le _ _).trans (by
          have h1 : ‖((|t| / (K : ℝ) : ℝ) : ℂ)‖ ≤ B := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact le_max_left _ _
          have h2 : ‖(2 : ℂ) * (indIic (-(M : ℚ)) x : ℂ)‖ ≤ B := by
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (indIic_nonneg _ _)]
            exact (mul_le_of_le_one_right zero_le_two (indIic_le_one _ _)).trans (le_max_right _ _)
          linarith))
        (fun x => (norm_add_le _ _).trans (by
          have h1 : ‖(2 : ℂ)‖ = 2 := by simp
          have h2 : ‖(-2 : ℂ) * (indIic (M : ℚ) x : ℂ)‖ ≤ 2 := by
            rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (indIic_nonneg _ _)]
            exact mul_le_of_le_one_right zero_le_two (indIic_le_one _ _)
          linarith))
      have heq_err : (fun x : ℝ => (errFn x : ℂ)) =
          fun x : ℝ => (((|t| / (K : ℝ) : ℝ) : ℂ) + (2 : ℂ) * (indIic (-(M : ℚ)) x : ℂ)) +
            ((2 : ℂ) + (-2 : ℂ) * (indIic (M : ℚ) x : ℂ)) := by
        ext x; simp only [errFn]; push_cast; ring
      rw [heq_err]
      filter_upwards [hadd3, hadd1, hadd2, hc1, hc2, hm1, hm2] with ω ha3 ha1 ha2 h1 h2 h3 h4
      rw [ha3, ha1, ha2, h1, h2, h3, h4]
      simp only [add_re, ofReal_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, neg_re,
        neg_im, neg_zero]
      dsimp only [cdfRat]
      ring
    -- Cesaro bound on ‖phiFn t - cesaroLim sFn‖
    have hsFn_bdd : ∀ x : ℝ, ‖sFn x‖ ≤ (L : ℝ) := fun x => by
      dsimp only [sFn]
      calc ‖∑ j : Fin L, Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) * (indIoc j x : ℂ)‖
          ≤ ∑ j : Fin L, ‖Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) * (indIoc j x : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin L, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, norm_cexp_mul_I, one_mul, Complex.norm_real]
            by_cases hx : x ∈ Set.Ioc (qL j : ℝ) (qR j : ℝ) <;> simp [indIoc, hx]
        _ = (L : ℝ) := by simp
    have hces_diff : cesaroLim X μ (fun x => Complex.exp ((t : ℂ) * (x : ℂ) * I) - sFn x) =ᵐ[μ]
        fun ω => phiFn X μ t ω - cesaroLim X μ sFn ω := by
      have hneg := cesaroLim_const_mul hX hexch (-1 : ℂ) hsFn_meas (Nat.cast_nonneg L) hsFn_bdd
      set B : ℝ := max 1 (L : ℝ)
      have hB : 0 ≤ B := le_trans zero_le_one (le_max_left 1 (L : ℝ))
      have hadd := cesaroLim_add hX hexch
        (f₁ := fun x => Complex.exp ((t : ℂ) * (x : ℂ) * I))
        (f₂ := fun x => (-1 : ℂ) * sFn x) (C := B)
        (by fun_prop) (measurable_const.mul hsFn_meas) hB
        (fun x => by rw [norm_cexp_mul_I]; exact le_max_left 1 (L : ℝ))
        (fun x => by
          rw [norm_mul, norm_neg, norm_one, one_mul]
          exact (hsFn_bdd x).trans (le_max_right 1 (L : ℝ)))
      have heq : (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I) - sFn x) =
          fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I) + (-1 : ℂ) * sFn x := by
        ext x; ring
      rw [heq]
      filter_upwards [hadd, hneg] with ω h1 h2
      rw [h1, h2]
      dsimp only [phiFn]
      ring
    have hnorm_le := cesaroLim_norm_le_real hX hexch
      (f := fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I) - sFn x)
      ((by fun_prop : Measurable fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I)).sub hsFn_meas)
      herr_meas (by positivity : 0 ≤ |t| / (K : ℝ) + 4) hpt_err herr_bdd
    -- Combine on GoodCDF set
    filter_upwards [goodCDF_ae hX hexch, hces_sFn, hces_err, hces_diff, hnorm_le]
      with ω hω hs_ae herr_ae hdiff_ae hnl_ae
    have : IsProbabilityMeasure (directingMeasure X μ ω) :=
      isProbabilityMeasure_directingMeasure ω
    -- Integral of sFn wrt η ω
    have hint_sFn : ∫ x, sFn x ∂(directingMeasure X μ ω) =
        ∑ j : Fin L, Complex.exp ((t : ℂ) * ((qL j : ℝ) : ℂ) * I) *
          ((cdfRat X μ (qR j) ω - cdfRat X μ (qL j) ω : ℝ) : ℂ) := by
      dsimp only [sFn]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_complex_ofReal]
        congr 2
        dsimp only [indIoc]
        rw [integral_indicator_one measurableSet_Ioc, Measure.real,
          directingMeasure_Ioc hω (qL j) (qR j),
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hω.2.1 (qL j) (qR j) (hq_le j)))]
      · intro j _
        refine Integrable.of_bound
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_const.indicator measurableSet_Ioc))).aestronglyMeasurable 1
          (ae_of_all _ fun x => ?_)
        rw [norm_mul, norm_cexp_mul_I, one_mul, Complex.norm_real]
        by_cases hx : x ∈ Set.Ioc (qL j : ℝ) (qR j : ℝ) <;> simp [indIoc, hx]
    -- Integral of errFn wrt η ω
    have hint_err : ∫ x, errFn x ∂(directingMeasure X μ ω) =
        |t| / (K : ℝ) + 2 * cdfRat X μ (-(M : ℚ)) ω + 2 * (1 - cdfRat X μ (M : ℚ) ω) := by
      have hi_mM : Integrable (indIic (-(M : ℚ))) (directingMeasure X μ ω) :=
        Integrable.of_bound (measurable_indIic _).aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
      have hi_M : Integrable (indIic (M : ℚ)) (directingMeasure X μ ω) :=
        Integrable.of_bound (measurable_indIic _).aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (indIic_nonneg _ _)]; exact indIic_le_one _ _)
      have h1 : ∫ x, indIic (-(M : ℚ)) x ∂(directingMeasure X μ ω) =
          cdfRat X μ (-(M : ℚ)) ω := by
        dsimp only [indIic]
        rw [integral_indicator_one measurableSet_Iic, Measure.real,
          directingMeasure_Iic hω (-(M : ℚ)), ENNReal.toReal_ofReal (hω.1 _).1]
      have h2 : ∫ x, indIic (M : ℚ) x ∂(directingMeasure X μ ω) = cdfRat X μ (M : ℚ) ω := by
        dsimp only [indIic]
        rw [integral_indicator_one measurableSet_Iic, Measure.real,
          directingMeasure_Iic hω (M : ℚ), ENNReal.toReal_ofReal (hω.1 _).1]
      have hint1 : Integrable (fun x => |t| / (K : ℝ) + 2 * indIic (-(M : ℚ)) x)
          (directingMeasure X μ ω) := (integrable_const _).add (hi_mM.const_mul 2)
      have hint2 : Integrable (fun x => 2 * (1 - indIic (M : ℚ) x))
          (directingMeasure X μ ω) := ((integrable_const 1).sub hi_M).const_mul 2
      dsimp only [errFn]
      rw [integral_add hint1 hint2,
        integral_add (integrable_const _) (hi_mM.const_mul 2),
        integral_const_mul, integral_const_mul,
        integral_sub (integrable_const 1) hi_M,
        integral_const, integral_const, h1, h2]
      simp
    -- Bound ‖charFun (η ω) t - ∫ sFn ∂(η ω)‖
    have hη_err : ‖charFun (directingMeasure X μ ω) t - ∫ x, sFn x ∂(directingMeasure X μ ω)‖ ≤
        |t| / (K : ℝ) + 2 * cdfRat X μ (-(M : ℚ)) ω + 2 * (1 - cdfRat X μ (M : ℚ) ω) := by
      have hint_exp : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I))
          (directingMeasure X μ ω) :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by rw [norm_cexp_mul_I])
      have hint_s : Integrable sFn (directingMeasure X μ ω) :=
        Integrable.of_bound hsFn_meas.aestronglyMeasurable (L : ℝ) (ae_of_all _ hsFn_bdd)
      have hint_e : Integrable errFn (directingMeasure X μ ω) :=
        Integrable.of_bound herr_meas.aestronglyMeasurable (|t| / (K : ℝ) + 4) (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (le_trans (norm_nonneg _) (hpt_err x))]
          exact herr_bdd x)
      rw [charFun_apply_real, ← integral_sub hint_exp hint_s]
      calc ‖∫ x, (Complex.exp ((t : ℂ) * (x : ℂ) * I) - sFn x) ∂(directingMeasure X μ ω)‖
          ≤ ∫ x, ‖Complex.exp ((t : ℂ) * (x : ℂ) * I) - sFn x‖ ∂(directingMeasure X μ ω) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, errFn x ∂(directingMeasure X μ ω) :=
            integral_mono (hint_exp.sub hint_s).norm hint_e hpt_err
        _ = |t| / (K : ℝ) + 2 * cdfRat X μ (-(M : ℚ)) ω + 2 * (1 - cdfRat X μ (M : ℚ) ω) :=
            hint_err
    -- Bound ‖phiFn t ω - cesaroLim sFn ω‖
    have hΦ_err : ‖phiFn X μ t ω - cesaroLim X μ sFn ω‖ ≤
        |t| / (K : ℝ) + 2 * cdfRat X μ (-(M : ℚ)) ω + 2 * (1 - cdfRat X μ (M : ℚ) ω) := by
      rw [← hdiff_ae, ← herr_ae]
      exact hnl_ae
    have hmatch_s : ∫ x, sFn x ∂(directingMeasure X μ ω) = cesaroLim X μ sFn ω :=
      hint_sFn.trans hs_ae.symm
    calc ‖charFun (directingMeasure X μ ω) t - phiFn X μ t ω‖
        = ‖(charFun (directingMeasure X μ ω) t - ∫ x, sFn x ∂(directingMeasure X μ ω)) -
            (phiFn X μ t ω - cesaroLim X μ sFn ω)‖ := by rw [hmatch_s]; ring_nf
      _ ≤ ‖charFun (directingMeasure X μ ω) t - ∫ x, sFn x ∂(directingMeasure X μ ω)‖ +
            ‖phiFn X μ t ω - cesaroLim X μ sFn ω‖ := norm_sub_le _ _
      _ ≤ 2 * (|t| / (K : ℝ)) + 4 * cdfRat X μ (-(M : ℚ)) ω +
            4 * (1 - cdfRat X μ (M : ℚ) ω) := by linarith
  -- Take countable intersection over M, K ≥ 1 and let K → ∞, M → ∞
  have hall : ∀ᵐ ω ∂μ, ∀ M K : ℕ, 1 ≤ M → 1 ≤ K →
      ‖charFun (directingMeasure X μ ω) t - phiFn X μ t ω‖ ≤
        2 * (|t| / (K : ℝ)) + 4 * cdfRat X μ (-(M : ℚ)) ω +
          4 * (1 - cdfRat X μ (M : ℚ) ω) := by
    rw [ae_all_iff]
    intro M
    rw [ae_all_iff]
    intro K
    by_cases hM : 1 ≤ M
    · by_cases hK : 1 ≤ K
      · filter_upwards [hstep M K hM hK] with ω hω _ _
        exact hω
      · exact ae_of_all _ fun _ _ h => absurd h hK
    · exact ae_of_all _ fun _ h _ => absurd h hM
  filter_upwards [goodCDF_ae hX hexch, hall] with ω hω hMK
  have hM_bound : ∀ M : ℕ, 1 ≤ M →
      ‖charFun (directingMeasure X μ ω) t - phiFn X μ t ω‖ ≤
        4 * cdfRat X μ (-(M : ℚ)) ω + 4 * (1 - cdfRat X μ (M : ℚ) ω) := by
    intro M hM
    have hK_tend : Tendsto (fun K : ℕ =>
        2 * (|t| / ((K : ℝ) + 1)) + 4 * cdfRat X μ (-(M : ℚ)) ω +
          4 * (1 - cdfRat X μ (M : ℚ) ω))
        atTop (𝓝 (4 * cdfRat X μ (-(M : ℚ)) ω + 4 * (1 - cdfRat X μ (M : ℚ) ω))) := by
      have hinv : Tendsto (fun K : ℕ => 2 * (|t| / ((K : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun K : ℕ => ((K : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using (h1.const_mul |t|).const_mul 2
      simpa using (hinv.add tendsto_const_nhds).add tendsto_const_nhds
    refine ge_of_tendsto hK_tend (Eventually.of_forall fun K => ?_)
    have h := hMK M (K + 1) hM (Nat.succ_pos K)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hM_tend : Tendsto (fun M : ℕ =>
      4 * cdfRat X μ (-((M + 1 : ℕ) : ℚ)) ω + 4 * (1 - cdfRat X μ ((M + 1 : ℕ) : ℚ) ω))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => cdfRat X μ (-((M + 1 : ℕ) : ℚ)) ω) atTop (𝓝 0) :=
      hω.2.2.2.1.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun M : ℕ => 1 - cdfRat X μ ((M + 1 : ℕ) : ℚ) ω) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hω.2.2.1.comp (tendsto_add_atTop_nat 1))
    simpa using (h1.const_mul 4).add (h2.const_mul 4)
  have hle0 : ‖charFun (directingMeasure X μ ω) t - phiFn X μ t ω‖ ≤ 0 :=
    ge_of_tendsto hM_tend (Eventually.of_forall fun M => hM_bound (M + 1) (Nat.succ_pos M))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

private lemma ae_norm_sq_charFun_directingMeasure_eq_all
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {a : ℝ} (ha : 0 < a)
    (hdiff : μ.map (fun ω => X 0 ω - X 1 ω) = gaussianReal 0 (⟨a, ha.le⟩ : ℝ≥0)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, ‖charFun (directingMeasure X μ ω) t‖ ^ 2 = Real.exp (-a * t ^ 2 / 2) := by
  have hq : ∀ᵐ ω ∂μ, ∀ q : ℚ,
      ‖charFun (directingMeasure X μ ω) (q : ℝ)‖ ^ 2 = Real.exp (-a * (q : ℝ) ^ 2 / 2) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [charFun_directingMeasure_ae_eq_phiFn hX hexch (q : ℝ),
      norm_sq_phiFn_ae_eq hX hexch ha hdiff (q : ℝ)] with ω h1 h2
    rw [h1, h2]
  filter_upwards [hq] with ω hω
  have : IsProbabilityMeasure (directingMeasure X μ ω) :=
    isProbabilityMeasure_directingMeasure ω
  have hc1 : Continuous (fun t : ℝ => ‖charFun (directingMeasure X μ ω) t‖ ^ 2) :=
    (continuous_charFun.norm).pow 2
  have hc2 : Continuous (fun t : ℝ => Real.exp (-a * t ^ 2 / 2)) := by fun_prop
  intro t
  exact congr_fun (Rat.denseRange_cast.equalizer hc1 hc2 (funext hω)) t

end DirectingMeasure

-- ============================================================================
-- Section 6: Symmetric Cramer Theorem via Borel-Caratheodory
-- ============================================================================

section Cramer

private theorem cramer_symmetric {η : Measure ℝ} [IsProbabilityMeasure η] {a : ℝ} (ha : 0 < a)
    (hη : ∀ t : ℝ, ‖charFun η t‖ ^ 2 = Real.exp (-a * t ^ 2 / 2)) :
    ∃ m : ℝ, ∀ t : ℝ,
      charFun η t = Complex.exp ((t : ℂ) * (m : ℂ) * I - (a : ℂ) * (t : ℂ) ^ 2 / 4) := by
  set a_nn : ℝ≥0 := ⟨a, ha.le⟩
  set γ : Measure ℝ := gaussianReal 0 a_nn
  have hγ_prob : IsProbabilityMeasure γ := by dsimp only [γ]; infer_instance
  set ν_diff : Measure ℝ := (η.prod η).map (fun p : ℝ × ℝ => p.1 - p.2)
  have hmeas_sub : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hν_prob : IsProbabilityMeasure ν_diff := Measure.isProbabilityMeasure_map hmeas_sub.aemeasurable
  have hcf_neg : ∀ t : ℝ, charFun η (-t) = starRingEnd ℂ (charFun η t) := by
    intro t
    simp only [charFun_apply_real]
    rw [← integral_conj]
    congr 1 with x
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hdiff_eq : ν_diff = γ := by
    apply Measure.ext_of_charFun
    ext t
    have h1 : charFun ν_diff t = charFun η t * charFun η (-t) := by
      rw [charFun_apply_real, integral_map hmeas_sub.aemeasurable (by fun_prop)]
      have hsplit : (fun p : ℝ × ℝ => Complex.exp ((t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ) * I)) =
          fun p : ℝ × ℝ => Complex.exp ((t : ℂ) * (p.1 : ℂ) * I) *
            Complex.exp (((-t : ℝ) : ℂ) * (p.2 : ℂ) * I) := by
        ext p
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsplit]
      simpa only [charFun_apply_real] using
        integral_prod_mul (μ := η) (ν := η)
          (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I))
          (fun y : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (y : ℂ) * I))
    rw [h1, hcf_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη t]
    dsimp only [γ]
    rw [charFun_gaussianReal]
    have hcoe : (a_nn : ℝ) = a := rfl
    simp only [hcoe, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  -- Choose R₀ > 0 such that 1/2 ≤ η (Icc (-R₀) R₀)
  obtain ⟨R₀, hR₀_pos, hR₀_mass⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ (1 / 2 : ℝ≥0∞) ≤ η (Set.Icc (-R₀) R₀) := by
    have hUnion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hmono : Monotone (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) := by
      intro m n hmn x hx
      have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htend : Tendsto (fun n : ℕ => η (Set.Icc (-(n : ℝ)) (n : ℝ))) atTop (𝓝 1) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := η) hmono
      rw [hUnion, measure_univ] at h1
      exact h1
    have hhalf_lt : (1 / 2 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds hhalf_lt)).exists
    refine ⟨(N : ℝ) + 1, by positivity, le_trans hN.le (measure_mono fun x hx => ?_)⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- Global MGF finiteness and bound via Tonelli
  have hmgf_int_and_le : ∀ y : ℝ,
      Integrable (fun x : ℝ => Real.exp (y * x)) η ∧
        mgf id η y ≤ 2 * Real.exp (|y| * R₀ + a * y ^ 2 / 2) := by
    intro y
    have hγ_lint : ∫⁻ u, ENNReal.ofReal (Real.exp (y * u)) ∂γ =
        ENNReal.ofReal (Real.exp (a * y ^ 2 / 2)) := by
      dsimp only [γ]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal y)
        (ae_of_all _ fun x => (Real.exp_pos _).le)]
      have := congr_fun (mgf_id_gaussianReal (μ := 0) (v := a_nn)) y
      have hcoe : (a_nn : ℝ) = a := rfl
      simpa [mgf, hcoe] using congrArg ENNReal.ofReal this
    have hprod_lint :
        (∫⁻ x, ENNReal.ofReal (Real.exp (y * x)) ∂η) *
          (∫⁻ w, ENNReal.ofReal (Real.exp (-y * w)) ∂η) =
        ENNReal.ofReal (Real.exp (a * y ^ 2 / 2)) := by
      rw [← hγ_lint, ← hdiff_eq,
        lintegral_map (by fun_prop) hmeas_sub,
        lintegral_prod _ (by fun_prop)]
      have hstep : ∀ x : ℝ,
          ∫⁻ w, ENNReal.ofReal (Real.exp (y * (x - w))) ∂η =
            ENNReal.ofReal (Real.exp (y * x)) * ∫⁻ w, ENNReal.ofReal (Real.exp (-y * w)) ∂η := by
        intro x
        rw [← lintegral_const_mul _ (by fun_prop)]
        congr 1 with w
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      simp_rw [hstep]
      rw [lintegral_mul_const _ (by fun_prop)]
    have hlow : ENNReal.ofReal (Real.exp (-|y| * R₀) / 2) ≤
        ∫⁻ w, ENNReal.ofReal (Real.exp (-y * w)) ∂η := by
      calc ENNReal.ofReal (Real.exp (-|y| * R₀) / 2)
          = ENNReal.ofReal (Real.exp (-|y| * R₀)) * (1 / 2 : ℝ≥0∞) := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos two_pos]
            simp [div_eq_mul_inv]
        _ ≤ ENNReal.ofReal (Real.exp (-|y| * R₀)) * η (Set.Icc (-R₀) R₀) := by gcongr
        _ = ∫⁻ _ in Set.Icc (-R₀) R₀, ENNReal.ofReal (Real.exp (-|y| * R₀)) ∂η := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ w in Set.Icc (-R₀) R₀, ENNReal.ofReal (Real.exp (-y * w)) ∂η := by
            refine setLIntegral_mono' measurableSet_Icc fun w hw => ENNReal.ofReal_le_ofReal ?_
            apply Real.exp_le_exp.mpr
            have hwabs : |w| ≤ R₀ := abs_le.mpr hw
            have h1 : y * w ≤ |y| * R₀ :=
              (le_abs_self _).trans (by rw [abs_mul]; gcongr)
            linarith
        _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-y * w)) ∂η := setLIntegral_le_lintegral _ _
    have hlint_le : ∫⁻ x, ENNReal.ofReal (Real.exp (y * x)) ∂η ≤
        ENNReal.ofReal (2 * Real.exp (|y| * R₀ + a * y ^ 2 / 2)) := by
      have hmul : (∫⁻ x, ENNReal.ofReal (Real.exp (y * x)) ∂η) *
          ENNReal.ofReal (Real.exp (-|y| * R₀) / 2) ≤
          ENNReal.ofReal (Real.exp (a * y ^ 2 / 2)) := by
        rw [← hprod_lint]
        gcongr
      have hfac : ((∫⁻ x, ENNReal.ofReal (Real.exp (y * x)) ∂η) *
            ENNReal.ofReal (Real.exp (-|y| * R₀) / 2)) *
            ENNReal.ofReal (2 * Real.exp (|y| * R₀)) ≤
          ENNReal.ofReal (Real.exp (a * y ^ 2 / 2)) *
            ENNReal.ofReal (2 * Real.exp (|y| * R₀)) := by
        gcongr
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hfac
      have hone : Real.exp (-|y| * R₀) / 2 * (2 * Real.exp (|y| * R₀)) = 1 := by
        have : Real.exp (-|y| * R₀) * Real.exp (|y| * R₀) = 1 := by
          rw [← Real.exp_add]
          simp
        linarith
      rw [hone, ENNReal.ofReal_one, mul_one] at hfac
      refine hfac.trans_eq ?_
      congr 1
      rw [Real.exp_add]
      ring
    have hint : Integrable (fun x : ℝ => Real.exp (y * x)) η := by
      refine ⟨(by fun_prop), ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun x : ℝ => ‖Real.exp (y * x)‖ₑ) = fun x => ENNReal.ofReal (Real.exp (y * x)) := by
        ext x
        rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      rw [heq]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    have h2 : ENNReal.ofReal (mgf id η y) ≤
        ENNReal.ofReal (2 * Real.exp (|y| * R₀ + a * y ^ 2 / 2)) := by
      simp only [mgf, id_eq]
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (Real.exp_pos _).le)]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  -- Entire function f = complexMGF id η
  have hexpSet : integrableExpSet id η = Set.univ := by
    ext y
    simpa [integrableExpSet] using (hmgf_int_and_le y).1
  set f : ℂ → ℂ := complexMGF id η
  have hf_diff : Differentiable ℂ f := by
    have h1 := differentiableOn_complexMGF (X := id) (μ := η)
    rw [hexpSet, interior_univ] at h1
    exact differentiableOn_univ.mp (by simpa using h1)
  have hf_anal : AnalyticOnNhd ℂ f Set.univ := by
    have h1 := analyticOnNhd_complexMGF (X := id) (μ := η)
    rw [hexpSet, interior_univ] at h1
    simpa using h1
  have hf_prod_eq : ∀ z : ℂ, f z * f (-z) = Complex.exp ((a : ℂ) * z ^ 2 / 2) := by
    have hg1 : AnalyticOnNhd ℂ (fun z => f z * f (-z)) Set.univ :=
      hf_anal.mul (hf_anal.comp analyticOnNhd_id.neg (Set.mapsTo_univ _ _))
    have hg2 : AnalyticOnNhd ℂ (fun z => Complex.exp ((a : ℂ) * z ^ 2 / 2)) Set.univ := by
      refine AnalyticOnNhd.cexp ?_
      exact ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).div analyticOnNhd_const
        (fun _ _ => two_ne_zero))
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z * f (-z) = Complex.exp ((a : ℂ) * z ^ 2 / 2) := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, h0V, hVU⟩ := hU
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
      set t : ℝ := r / 2
      have ht_pos : 0 < t := half_pos hr_pos
      set z : ℂ := (t : ℂ) * I
      have hz_ne : z ≠ 0 := by
        simp only [z, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, I_ne_zero, or_false]
        exact ht_pos.ne'
      have hz_U : z ∈ U := hVU ⟨hr_ball (by
        simp [Metric.mem_ball, z, t, abs_of_pos hr_pos]
        linarith), hz_ne⟩
      refine ⟨z, hz_U, ?_⟩
      have hneg : -z = ((-t : ℝ) : ℂ) * I := by simp [z]
      rw [hneg, show f z = charFun η t from complexMGF_id_mul_I t,
        show f (((-t : ℝ) : ℂ) * I) = charFun η (-t) from complexMGF_id_mul_I (-t),
        hcf_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη t, Complex.ofReal_exp]
      congr 1
      simp only [z, mul_pow, I_sq, mul_neg, mul_one]
      push_cast
      ring
    have heq := hg1.eqOn_of_preconnected_of_frequently_eq hg2 isPreconnected_univ
      (Set.mem_univ 0) hfreq
    intro z
    exact heq (Set.mem_univ z)
  have hf_ne : ∀ z : ℂ, f z ≠ 0 := by
    intro z hz
    have h := hf_prod_eq z
    rw [hz, zero_mul] at h
    exact Complex.exp_ne_zero _ h.symm
  -- Global logarithm h with h 0 = 0 and exp ∘ h = f
  have hquot_diff : Differentiable ℂ (fun z => deriv f z / f z) := by
    have hdf : Differentiable ℂ (deriv f) :=
      differentiableOn_univ.mp (hf_diff.differentiableOn.deriv isOpen_univ)
    exact hdf.div hf_diff hf_ne
  obtain ⟨h, hh0, hh_deriv⟩ := hquot_diff.isExactOn_univ.with_val_at 0 0
  have hh_diff : Differentiable ℂ h := fun z => (hh_deriv z (Set.mem_univ z)).differentiableAt
  have hf_eq_exp : ∀ z : ℂ, f z = Complex.exp (h z) := by
    have hq_deriv : ∀ z : ℂ,
        HasDerivAt (fun w => f w * Complex.exp (-h w)) 0 z := by
      intro z
      have h1 : HasDerivAt f (deriv f z) z := (hf_diff z).hasDerivAt
      have h2 : HasDerivAt (fun w => Complex.exp (-h w))
          (Complex.exp (-h z) * -(deriv f z / f z)) z :=
        ((hh_deriv z (Set.mem_univ z)).neg).cexp
      have hfz : f z ≠ 0 := hf_ne z
      have hzero : deriv f z * Complex.exp (-h z) +
          f z * (Complex.exp (-h z) * -(deriv f z / f z)) = 0 := by
        rw [mul_neg, mul_neg, mul_comm (Complex.exp (-h z)), ← mul_assoc,
          mul_div_cancel₀ _ hfz]
        ring
      rw [← hzero]
      exact h1.mul h2
    have hconst : ∀ z : ℂ, f z * Complex.exp (-h z) = f 0 * Complex.exp (-h 0) :=
      fun z => is_const_of_deriv_eq_zero (fun w => (hq_deriv w).differentiableAt)
        (fun w => (hq_deriv w).deriv) z 0
    have hf0 : f 0 = 1 := by
      simp [f, complexMGF]
    intro z
    have hz := hconst z
    rw [hf0, hh0, neg_zero, Complex.exp_zero, mul_one] at hz
    calc f z = (f z * Complex.exp (-h z)) * Complex.exp (h z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (h z) := by rw [hz, one_mul]
  -- Real-part growth bound on h
  have hh_re_le : ∀ z : ℂ, (h z).re ≤ Real.log 2 + R₀ * ‖z‖ + (a / 2) * ‖z‖ ^ 2 := by
    intro z
    have h1 : Real.exp (h z).re ≤ 2 * Real.exp (R₀ * ‖z‖ + (a / 2) * ‖z‖ ^ 2) := by
      calc Real.exp (h z).re
          = ‖Complex.exp (h z)‖ := (Complex.norm_exp (h z)).symm
        _ = ‖f z‖ := by rw [hf_eq_exp]
        _ ≤ mgf id η z.re := norm_complexMGF_le_mgf
        _ ≤ 2 * Real.exp (|z.re| * R₀ + a * z.re ^ 2 / 2) := (hmgf_int_and_le z.re).2
        _ ≤ 2 * Real.exp (R₀ * ‖z‖ + (a / 2) * ‖z‖ ^ 2) := by
            have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
            have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
              have : z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
              rw [this]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [hR₀_pos, ha])) two_pos.le
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  -- Borel-Caratheodory + Cauchy estimate => iteratedDeriv 3 h = 0
  have hh_deriv3 : ∀ c : ℂ, iteratedDeriv 3 h c = 0 := by
    intro c
    set K : ℝ := Real.log 2 + 4 * R₀ + 8 * a + 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hK_pos : 0 < K := by positivity
    have hbound : ∀ R : ℝ, max 1 ‖c‖ ≤ R → ‖iteratedDeriv 3 h c‖ ≤ 12 * K / R := by
      intro R hR
      have h1R : 1 ≤ R := (le_max_left _ _).trans hR
      have hcR : ‖c‖ ≤ R := (le_max_right _ _).trans hR
      have hR_pos : 0 < R := by linarith
      have hR_sq : R ≤ R ^ 2 := by nlinarith
      have h1R_sq : 1 ≤ R ^ 2 := by nlinarith
      have hmaps : Set.MapsTo h (Metric.ball 0 (4 * R)) {w | w.re ≤ K * R ^ 2} := by
        intro w hw
        simp only [Metric.mem_ball, dist_zero_right] at hw
        simp only [Set.mem_ofPred_eq]
        have h1 := hh_re_le w
        have hwnorm : ‖w‖ ≤ 4 * R := hw.le
        have hwsq : ‖w‖ ^ 2 ≤ 16 * R ^ 2 := by nlinarith [norm_nonneg w]
        nlinarith
      have hsphere : ∀ w ∈ Metric.sphere c R, ‖h w‖ ≤ 2 * K * R ^ 2 := by
        intro w hw
        have hdist : ‖w - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
        have hw_le : ‖w‖ ≤ 2 * R := by
          calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
            _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
            _ = R + ‖c‖ := by rw [hdist]
            _ ≤ 2 * R := by linarith
        have hw_mem : w ∈ Metric.ball 0 (4 * R) := by
          simp only [Metric.mem_ball, dist_zero_right]
          linarith
        have hbc := Complex.borelCaratheodory_zero (M := K * R ^ 2) (by positivity)
          hh_diff.differentiableOn hmaps (by positivity) hw_mem hh0
        calc ‖h w‖
            ≤ 2 * (K * R ^ 2) * ‖w‖ / (4 * R - ‖w‖) := hbc
          _ ≤ 2 * (K * R ^ 2) * (2 * R) / (4 * R - 2 * R) := by
              apply div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith)
          _ = 2 * K * R ^ 2 := by
              have : (4 * R - 2 * R) = 2 * R := by ring
              rw [this]
              field_simp
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 hR_pos
        hh_diff.diffContOnCl hsphere
      calc ‖iteratedDeriv 3 h c‖
          ≤ ↑(Nat.factorial 3) * (2 * K * R ^ 2) / R ^ 3 := hcauchy
        _ = 12 * K / R := by
            norm_num [Nat.factorial]
            field_simp
            ring
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    set R : ℝ := max (max 1 ‖c‖) (12 * K / ε)
    have hR1 : max 1 ‖c‖ ≤ R := le_max_left _ _
    have hR2 : 12 * K / ε ≤ R := le_max_right _ _
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR2
    calc ‖iteratedDeriv 3 h c‖
        ≤ 12 * K / R := hbound R hR1
      _ ≤ 12 * K / (12 * K / ε) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hR2
      _ = ε := by field_simp
  -- Integrate iteratedDeriv 3 h = 0 three times => h is quadratic
  have hh_d1_diff : Differentiable ℂ (deriv h) :=
    differentiableOn_univ.mp (hh_diff.differentiableOn.deriv isOpen_univ)
  have hh_d2_diff : Differentiable ℂ (iteratedDeriv 2 h) := by
    have : iteratedDeriv 2 h = deriv (deriv h) := by
      ext z; simp [iteratedDeriv_succ]
    rw [this]
    exact differentiableOn_univ.mp (hh_d1_diff.differentiableOn.deriv isOpen_univ)
  have hh_d2_const : ∀ z : ℂ, iteratedDeriv 2 h z = iteratedDeriv 2 h 0 := by
    intro z
    refine is_const_of_deriv_eq_zero hh_d2_diff (fun w => ?_) z 0
    have := hh_deriv3 w
    simpa [iteratedDeriv_succ] using this
  set c₁ : ℂ := deriv h 0
  set c₂ : ℂ := iteratedDeriv 2 h 0 / 2
  have hh_d1_eq : ∀ z : ℂ, deriv h z = c₁ + 2 * c₂ * z := by
    have hdiff : Differentiable ℂ (fun w => deriv h w - (c₁ + 2 * c₂ * w)) :=
      hh_d1_diff.sub ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))
    have hzero : ∀ w : ℂ, deriv (fun u => deriv h u - (c₁ + 2 * c₂ * u)) w = 0 := by
      intro w
      have h1 : HasDerivAt (deriv h) (iteratedDeriv 2 h w) w := by
        have h2 := (hh_d1_diff w).hasDerivAt
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
      have h2 : HasDerivAt (fun u => c₁ + 2 * c₂ * u) (2 * c₂) w := by
        have hmul : HasDerivAt (fun u => 2 * c₂ * u) (2 * c₂) w := by
          simpa using (hasDerivAt_id w).const_mul (2 * c₂)
        have hadd := (hasDerivAt_const w c₁).add hmul
        rwa [zero_add] at hadd
      have hsub : HasDerivAt (fun u => deriv h u - (c₁ + 2 * c₂ * u))
          (iteratedDeriv 2 h w - 2 * c₂) w := h1.sub h2
      rw [hsub.deriv, hh_d2_const w]
      simp only [c₂]
      ring
    intro z
    have hconst := is_const_of_deriv_eq_zero hdiff hzero z 0
    simp only [c₁, mul_zero, add_zero, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  have hh_quad : ∀ z : ℂ, h z = c₁ * z + c₂ * z ^ 2 := by
    have hdiff : Differentiable ℂ (fun w => h w - (c₁ * w + c₂ * w ^ 2)) :=
      hh_diff.sub (((differentiable_const _).mul differentiable_id).add
        ((differentiable_const _).mul (differentiable_id.pow 2)))
    have hzero : ∀ w : ℂ, deriv (fun u => h u - (c₁ * u + c₂ * u ^ 2)) w = 0 := by
      intro w
      have h1 : HasDerivAt h (deriv h w) w := (hh_diff w).hasDerivAt
      have h2 : HasDerivAt (fun u => c₁ * u + c₂ * u ^ 2) (c₁ + 2 * c₂ * w) w := by
        have ha1 : HasDerivAt (fun u => c₁ * u) c₁ w := by
          simpa using (hasDerivAt_id w).const_mul c₁
        have ha2 : HasDerivAt (fun u => c₂ * u ^ 2) (2 * c₂ * w) w := by
          have hpow := (hasDerivAt_pow 2 w).const_mul c₂
          have hval : c₂ * ((2 : ℕ) * w ^ (2 - 1)) = 2 * c₂ * w := by
            norm_num; ring
          rwa [hval] at hpow
        exact ha1.add ha2
      have hsub : HasDerivAt (fun u => h u - (c₁ * u + c₂ * u ^ 2))
          (deriv h w - (c₁ + 2 * c₂ * w)) w := h1.sub h2
      rw [hsub.deriv, hh_d1_eq w, sub_self]
    intro z
    have hconst := is_const_of_deriv_eq_zero hdiff hzero z 0
    simp only [hh0, mul_zero, zero_pow two_ne_zero, add_zero, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  -- Identify c₂ = a / 4 and c₁.im = 0
  have hc2 : c₂ = (a : ℂ) / 4 := by
    set d : ℂ := 2 * c₂ - (a : ℂ) / 2
    have hexp1 : ∀ z : ℂ, Complex.exp (d * z ^ 2) = 1 := by
      intro z
      have h1 := hf_prod_eq z
      rw [hf_eq_exp z, hf_eq_exp (-z), ← Complex.exp_add] at h1
      have h2 : h z + h (-z) - (a : ℂ) * z ^ 2 / 2 = d * z ^ 2 := by
        rw [hh_quad z, hh_quad (-z)]
        simp only [d]
        ring
      rw [← h2, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    have hderiv : HasDerivAt (fun z : ℂ => Complex.exp (d * z ^ 2))
        (Complex.exp (d * (1 : ℂ) ^ 2) * (d * (2 * 1))) 1 := by
      have hp : HasDerivAt (fun z : ℂ => d * z ^ 2) (d * (2 * 1)) 1 := by
        have hpow := (hasDerivAt_pow 2 (1 : ℂ)).const_mul d
        have hval : d * ((2 : ℕ) * (1 : ℂ) ^ (2 - 1)) = d * (2 * 1) := by norm_num
        rwa [hval] at hpow
      exact hp.cexp
    have hderiv0 : deriv (fun z : ℂ => Complex.exp (d * z ^ 2)) 1 = 0 := by
      have : (fun z : ℂ => Complex.exp (d * z ^ 2)) = fun _ => (1 : ℂ) := funext hexp1
      rw [this, deriv_const]
    rw [hderiv.deriv] at hderiv0
    have hd0 : d = 0 := by
      rcases mul_eq_zero.mp hderiv0 with h | h
      · exact absurd h (Complex.exp_ne_zero _)
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · norm_num at h
    have : 2 * c₂ = (a : ℂ) / 2 := sub_eq_zero.mp hd0
    linear_combination this / 2
  have hc1_im : c₁.im = 0 := by
    have ht1 : Real.exp (-a * (1 : ℝ) ^ 2 / 2) =
        Real.exp (2 * (h ((1 : ℝ) * I)).re) := by
      calc Real.exp (-a * (1 : ℝ) ^ 2 / 2)
          = ‖charFun η 1‖ ^ 2 := (hη 1).symm
        _ = ‖f ((1 : ℝ) * I)‖ ^ 2 := by
            rw [show f ((1 : ℝ) * I) = charFun η 1 from complexMGF_id_mul_I 1]
        _ = ‖Complex.exp (h ((1 : ℝ) * I))‖ ^ 2 := by rw [hf_eq_exp]
        _ = (Real.exp (h ((1 : ℝ) * I)).re) ^ 2 := by rw [Complex.norm_exp]
        _ = Real.exp (2 * (h ((1 : ℝ) * I)).re) := by rw [← Real.exp_nat_mul]; norm_num
    have hre1 : (h ((1 : ℝ) * I)).re = -c₁.im - a / 4 := by
      rw [hh_quad, hc2]
      simp [sq, mul_re]
      ring
    have heq := Real.exp_injective ht1
    rw [hre1] at heq
    linarith
  set m : ℝ := c₁.re
  refine ⟨m, fun t => ?_⟩
  have hc1_eq : c₁ = (m : ℂ) := Complex.ext rfl (by simp [hc1_im])
  rw [← complexMGF_id_mul_I, show complexMGF id η ((t : ℂ) * I) = f ((t : ℂ) * I) from rfl,
    hf_eq_exp, hh_quad, hc1_eq, hc2]
  congr 1
  simp only [mul_pow, I_sq]
  ring

end Cramer

-- ============================================================================
-- Section 7: Final Assembly - Random-Mean Cancellation and Multivariate Gaussianity
-- ============================================================================

section FinalAssembly

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

private lemma charFun_finite_linear_comb
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω))
    {v c a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) (havc : a = 2 * (v - c))
    (hX0 : μ.map (X 0) = gaussianReal 0 (⟨v, hv⟩ : ℝ≥0))
    (hdiff : μ.map (fun ω => X 0 ω - X 1 ω) = gaussianReal 0 (⟨a, ha.le⟩ : ℝ≥0))
    (n : ℕ) (t : Fin n → ℝ) :
    ∫ ω, Complex.exp (((∑ r : Fin n, t r * X r ω : ℝ) : ℂ) * I) ∂μ =
      Complex.exp (-(↑(v - c) * (∑ r : Fin n, (t r : ℂ) ^ 2) +
        (c : ℂ) * ((∑ r : Fin n, t r : ℝ) : ℂ) ^ 2) / 2) := by
  set T : ℝ := ∑ r : Fin n, t r
  have hae_r : ∀ᵐ ω ∂μ, ∀ r : Fin n,
      charFun (directingMeasure X μ ω) (t r) = phiFn X μ (t r) ω :=
    ae_all_iff.mpr fun r => charFun_directingMeasure_ae_eq_phiFn hX hexch (t r)
  have hae_T : (fun ω => charFun (directingMeasure X μ ω) T) =ᵐ[μ] phiFn X μ T :=
    charFun_directingMeasure_ae_eq_phiFn hX hexch T
  have hae_all := ae_norm_sq_charFun_directingMeasure_eq_all hX hexch ha hdiff
  -- Pointwise algebraic cancellation of m(ω)
  have hcancel : (fun ω => ∏ r : Fin n, phiFn X μ (t r) ω) =ᵐ[μ]
      fun ω => Complex.exp ((a : ℂ) * (T : ℂ) ^ 2 / 4 -
        (a : ℂ) * (∑ r : Fin n, (t r : ℂ) ^ 2) / 4) * phiFn X μ T ω := by
    filter_upwards [hae_all, hae_r, hae_T] with ω hω_all hω_r hω_T
    have : IsProbabilityMeasure (directingMeasure X μ ω) :=
      isProbabilityMeasure_directingMeasure ω
    obtain ⟨m, hm⟩ := cramer_symmetric ha hω_all
    have hprod_eq : ∏ r : Fin n, phiFn X μ (t r) ω =
        Complex.exp (∑ r : Fin n, ((t r : ℂ) * (m : ℂ) * I - (a : ℂ) * (t r : ℂ) ^ 2 / 4)) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← hω_r r, hm (t r)]
    have hT_eq : phiFn X μ T ω =
        Complex.exp ((T : ℂ) * (m : ℂ) * I - (a : ℂ) * (T : ℂ) ^ 2 / 4) := by
      rw [← hω_T, hm T]
    rw [hprod_eq, hT_eq, ← Complex.exp_add]
    congr 1
    have hsum_split : ∑ r : Fin n, ((t r : ℂ) * (m : ℂ) * I - (a : ℂ) * (t r : ℂ) ^ 2 / 4) =
        (T : ℂ) * (m : ℂ) * I - (a : ℂ) * (∑ r : Fin n, (t r : ℂ) ^ 2) / 4 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
        ← Finset.mul_sum]
      simp only [T, Complex.ofReal_sum]
    rw [hsum_split]
    ring
  -- Integrate both sides
  have hLHS : ∫ ω, ∏ r : Fin n, phiFn X μ (t r) ω ∂μ =
      ∫ ω, Complex.exp (((∑ r : Fin n, t r * X r ω : ℝ) : ℂ) * I) ∂μ := by
    have h1 := integral_prod_cesaroLim hX hexch
      (fun r : Fin n => fun x : ℝ => Complex.exp ((t r : ℂ) * (x : ℂ) * I))
      (fun r => by fun_prop) zero_le_one (fun r x => by rw [norm_cexp_mul_I])
    rw [show (fun ω => ∏ r : Fin n, phiFn X μ (t r) ω) =
        fun ω => ∏ r : Fin n, cesaroLim X μ
          (fun x : ℝ => Complex.exp ((t r : ℂ) * (x : ℂ) * I)) ω from rfl, h1]
    congr 1 with ω
    rw [← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  have hRHS_phi : ∫ ω, phiFn X μ T ω ∂μ = Complex.exp (-(v : ℂ) * (T : ℂ) ^ 2 / 2) := by
    have him := integral_map (μ := μ) (hX 0).aemeasurable
      (f := fun x : ℝ => Complex.exp ((T : ℂ) * (x : ℂ) * I)) (by fun_prop)
    have hcf := charFun_gaussianReal (μ := 0) (v := (⟨v, hv⟩ : ℝ≥0)) T
    rw [show phiFn X μ T = cesaroLim X μ (fun x : ℝ => Complex.exp ((T : ℂ) * (x : ℂ) * I)) from rfl,
      integral_cesaroLim_eq hX hexch (by fun_prop) zero_le_one (fun x => by rw [norm_cexp_mul_I]),
      ← him, ← charFun_apply_real, hX0, hcf]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    change -((v : ℂ) * (T : ℂ) ^ 2 / 2) = _
    ring
  rw [← hLHS, integral_congr_ae hcancel, integral_const_mul, hRHS_phi, ← Complex.exp_add]
  congr 1
  have havcC : (a : ℂ) = 2 * ((v : ℂ) - (c : ℂ)) := by exact_mod_cast havc
  rw [havcC]
  push_cast
  ring

private theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        μ.map (fun ω (i : Fin n) => X (σ i) ω) = μ.map (fun ω (i : Fin n) => X i ω)) →
      IsGaussian (μ.map fun ω => (X 0 ω, X 1 ω)) →
      ∫ ω, X 0 ω ∂μ = 0 → ∫ ω, X 1 ω ∂μ = 0 →
      ∀ n : ℕ, IsGaussian (μ.map fun ω (i : Fin n) => X i ω) := by
  intro Ω _ μ _ X hX hexch hG hm0 hm1
  set v : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂μ
  set c : ℝ := ∫ ω, X 0 ω * X 1 ω ∂μ
  set a : ℝ := ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂μ
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ c := covariance_nonneg hX hexch hG
  have ha_nonneg : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hL2 : ∀ i, MemLp (X i) 2 μ := memLp_X_two hX hexch hG
  have havc : a = 2 * (v - c) := by
    have hX0_sq : Integrable (fun ω => (X 0 ω) ^ 2) μ := (hL2 0).integrable_sq
    have hX1_sq : Integrable (fun ω => (X 1 ω) ^ 2) μ := (hL2 1).integrable_sq
    have hX01 : Integrable (fun ω => X 0 ω * X 1 ω) μ := (hL2 0).integrable_mul (hL2 1)
    have hX1_eq : ∫ ω, (X 1 ω) ^ 2 ∂μ = v :=
      integral_single_eq hX hexch 1 (g := fun x : ℝ => x ^ 2) (by fun_prop)
    have hexp : (fun ω => (X 0 ω - X 1 ω) ^ 2) =
        fun ω => (X 0 ω) ^ 2 - 2 * (X 0 ω * X 1 ω) + (X 1 ω) ^ 2 := by
      ext ω; ring
    have hint1 : Integrable (fun ω => (X 0 ω) ^ 2 - 2 * (X 0 ω * X 1 ω)) μ :=
      hX0_sq.sub (hX01.const_mul 2)
    dsimp only [a]
    rw [hexp, integral_add hint1 hX1_sq, integral_sub hX0_sq (hX01.const_mul 2),
      integral_const_mul, hX1_eq]
    dsimp only [v, c]
    ring
  by_cases ha0 : a = 0
  · exact main_of_a_eq_zero hX hexch hG hm0 ha0
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
  have hX0_gauss : μ.map (X 0) = gaussianReal 0 (⟨v, hv⟩ : ℝ≥0) :=
    map_X0_eq_gaussianReal hX hG hm0
  have hdiff_gauss : μ.map (fun ω => X 0 ω - X 1 ω) = gaussianReal 0 (⟨a, ha_pos.le⟩ : ℝ≥0) :=
    map_X0_sub_X1_eq_gaussianReal hX hG hm0 hm1
  intro n
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  let w : Fin n → ℝ := fun r => L (Pi.single r 1)
  have hL_eq : ∀ x : Fin n → ℝ, L x = ∑ r : Fin n, w r * x r := by
    intro x
    have hx : x = ∑ r : Fin n, x r • Pi.single r (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  set V : ℝ := (v - c) * (∑ r : Fin n, (w r) ^ 2) + c * (∑ r : Fin n, w r) ^ 2
  have hV_nonneg : 0 ≤ V := by
    have hvc : 0 ≤ v - c := by linarith
    have hsum_sq : 0 ≤ ∑ r : Fin n, (w r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact add_nonneg (mul_nonneg hvc hsum_sq) (mul_nonneg hc (sq_nonneg _))
  set V_nn : ℝ≥0 := ⟨V, hV_nonneg⟩
  refine ⟨0, V_nn, ?_⟩
  have hvec_meas : Measurable (fun ω (i : Fin n) => X i ω) :=
    measurable_pi_lambda _ fun i => hX i
  have : IsProbabilityMeasure (μ.map fun ω (i : Fin n) => X i ω) :=
    Measure.isProbabilityMeasure_map hvec_meas.aemeasurable
  have : IsProbabilityMeasure ((μ.map fun ω (i : Fin n) => X i ω).map L) :=
    Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  have : IsProbabilityMeasure (gaussianReal 0 V_nn) := inferInstance
  apply Measure.ext_of_charFun
  ext u
  rw [Measure.map_map L.continuous.measurable hvec_meas, charFun_apply_real,
    integral_map (L.continuous.measurable.comp hvec_meas).aemeasurable (by fun_prop)]
  simp only [Function.comp_apply]
  have hexp_eq : (fun ω => Complex.exp ((u : ℂ) * ((L (fun i => X i ω) : ℝ) : ℂ) * I)) =
      fun ω => Complex.exp (((∑ r : Fin n, (u * w r) * X r ω : ℝ) : ℂ) * I) := by
    ext ω
    congr 1
    rw [hL_eq]
    simp only [Finset.mul_sum, mul_assoc, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hexp_eq, charFun_finite_linear_comb hX hexch hv ha_pos havc hX0_gauss hdiff_gauss n
    (fun r => u * w r), charFun_gaussianReal]
  have hcoe : (V_nn : ℝ) = V := rfl
  simp only [hcoe, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  congr 1
  simp only [V, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_pow]
  have h1 : ∑ r : Fin n, ((u : ℂ) * (w r : ℂ)) ^ 2 = (u : ℂ) ^ 2 * ∑ r : Fin n, (w r : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have h2 : (∑ r : Fin n, (u : ℂ) * (w r : ℂ)) ^ 2 = (u : ℂ) ^ 2 * (∑ r : Fin n, (w r : ℂ)) ^ 2 := by
    rw [← Finset.mul_sum]
    ring
  rw [h1, h2]
  ring

end FinalAssembly

end Arxiv260618654Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_18654.main :=
  Arxiv260618654Proof.main_proof

