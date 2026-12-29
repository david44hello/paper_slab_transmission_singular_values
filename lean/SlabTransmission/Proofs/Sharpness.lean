-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.EulerTail

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.Sharpness

open SlabTransmission.FreeSlab SlabTransmission.BoxEigenbasis
open SlabTransmission.BoxPairing SlabTransmission.BoxFreeLimit
open SlabTransmission.EndComparison SlabTransmission.EndPositivity
open SlabTransmission.EndOperators SlabTransmission.SingularValuesBasic

/-! ## Section 1: Elementary Hilbert-space singular value bounds -/

private lemma integrable_finset_sum_s {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_s {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_s s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma inner_L2Section_smul_left {k : ℕ} {S : Set (Euc k)} (c : ℝ) (x y : L2Section k S) :
    ⟪c • x, y⟫ = c * ⟪x, y⟫ := real_inner_smul_left (x : L2Plane k) (y : L2Plane k) c

private lemma inner_L2Section_smul_right {k : ℕ} {S : Set (Euc k)} (c : ℝ) (x y : L2Section k S) :
    ⟪x, c • y⟫ = c * ⟪x, y⟫ := real_inner_smul_right (x : L2Plane k) (y : L2Plane k) c

private lemma clm_finset_sum_apply {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E →L[ℝ] F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f a x + (∑ i ∈ s, f i) x = f a x + ∑ i ∈ s, f i x
    rw [ih]

private lemma inner_orthonormal_self {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ι → H} (hv : Orthonormal ℝ v) (i : ι) : ⟪v i, v i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow]

private lemma norm_sq_sum_orthonormal {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) {v : ι → H} (hv : Orthonormal ℝ v) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · rw [inner_orthonormal_self hv i]; ring
  · intro j _ hji; rw [hv.2 hji]; ring
  · intro hni; exact absurd hi hni

private lemma bessel_finset {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) {v : ι → H} (hv : Orthonormal ℝ v) (x : H) :
    ∑ i ∈ s, ⟪v i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hnn : 0 ≤ ‖x - ∑ i ∈ s, ⟪v i, x⟫ • v i‖ ^ 2 := sq_nonneg _
  have hexp : ‖x - ∑ i ∈ s, ⟪v i, x⟫ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ⟪v i, x⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_sq_sum_orthonormal s hv, inner_sum]
    have hcross : ∑ i ∈ s, ⟪x, ⟪v i, x⟫ • v i⟫ = ∑ i ∈ s, ⟪v i, x⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, real_inner_comm, sq]
    rw [hcross]; ring
  linarith

/-- Min-max lower bound for `singularValue T N`: if `v : Fin (N + 1) → H₁` is orthonormal
and `‖T (∑ a_i v_i)‖ ≥ c * √(∑ a_i²)` for all `a`, then `c ≤ singularValue T N`. -/
lemma singularValue_ge_of_orthonormal_lower {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {N : ℕ} {c : ℝ} (_hc : 0 ≤ c)
    (v : Fin (N + 1) → H₁) (hv : Orthonormal ℝ v)
    (hlow : ∀ a : Fin (N + 1) → ℝ,
      c * Real.sqrt (∑ i : Fin (N + 1), (a i) ^ 2) ≤ ‖T (∑ i : Fin (N + 1), a i • v i)‖) :
    c ≤ singularValue T N := by
  refine le_csInf ?_ ?_
  · refine ⟨‖T‖, 0, ?_, ?_, by simp⟩
    · change FiniteDimensional ℝ (LinearMap.range (0 : H₁ →ₗ[ℝ] H₂))
      rw [LinearMap.range_zero]; infer_instance
    · change Module.finrank ℝ (LinearMap.range (0 : H₁ →ₗ[ℝ] H₂)) ≤ N
      rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  · rintro r ⟨F, hF_fd, hF_rank, hFr⟩
    have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
    let L : (Fin (N + 1) → ℝ) →ₗ[ℝ] LinearMap.range F.toLinearMap :=
      { toFun := fun a => ⟨F (∑ i : Fin (N + 1), a i • v i), ⟨_, rfl⟩⟩
        map_add' := fun a b => by
          ext; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]; rfl
        map_smul' := fun t a => by
          ext; simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, map_smul]; rfl }
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_fin] at hle
      omega
    have hker : ∃ a : Fin (N + 1) → ℝ, a ≠ 0 ∧ L a = 0 := by
      by_contra hall
      push Not at hall
      apply hnot_inj
      intro a b hab
      have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
      by_contra hne
      exact hall (a - b) (sub_ne_zero.mpr hne) hsub
    obtain ⟨a, ha_ne, ha_ker⟩ := hker
    let x : H₁ := ∑ i : Fin (N + 1), a i • v i
    have hFx : F x = 0 := congrArg Subtype.val ha_ker
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin (N + 1), (a i) ^ 2 :=
      norm_sq_sum_orthonormal Finset.univ hv a
    have hsum_pos : 0 < ∑ i : Fin (N + 1), (a i) ^ 2 := by
      have hex : ∃ i, a i ≠ 0 := by
        by_contra h0; push Not at h0; exact ha_ne (funext h0)
      obtain ⟨i₀, hi₀⟩ := hex
      have h1 : 0 < (a i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      have h2 : (a i₀) ^ 2 ≤ ∑ i : Fin (N + 1), (a i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (a i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      linarith
    have hx_norm : ‖x‖ = Real.sqrt (∑ i : Fin (N + 1), (a i) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg x), hnorm_sq]
    have hx_pos : 0 < ‖x‖ := by rw [hx_norm]; exact Real.sqrt_pos.mpr hsum_pos
    have h1 : c * ‖x‖ ≤ ‖T x‖ := by rw [hx_norm]; exact hlow a
    have h2 : ‖T x‖ ≤ r * ‖x‖ := by
      calc ‖T x‖ = ‖(T - F) x‖ := by simp [hFx]
        _ ≤ ‖T - F‖ * ‖x‖ := (T - F).le_opNorm x
        _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_right hFr hx_pos.le
    nlinarith

/-- Biorthonormal diagonal lower bound: if `v, w : Fin (N + 1) → H` are orthonormal,
`⟪w i, T (v j)⟫ = 0` for `i ≠ j`, and `⟪w i, T (v i)⟫ ≥ c ≥ 0`, then `c ≤ singularValue T j`
for all `j ≤ N`. -/
lemma singularValue_ge_of_biorthonormal_diag {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : Fin (N + 1) → H₁) (hv : Orthonormal ℝ v)
    (w : Fin (N + 1) → H₂) (hw : Orthonormal ℝ w)
    (hoff : ∀ i j : Fin (N + 1), i ≠ j → ⟪w i, T (v j)⟫ = 0)
    (hdiag : ∀ i : Fin (N + 1), c ≤ ⟪w i, T (v i)⟫) :
    ∀ j ≤ N, c ≤ singularValue T j := by
  have hN : c ≤ singularValue T N := by
    refine singularValue_ge_of_orthonormal_lower T hc v hv fun a => ?_
    let x : H₁ := ∑ i : Fin (N + 1), a i • v i
    have hbes := bessel_finset Finset.univ hw (T x)
    have hinner_i : ∀ i : Fin (N + 1), ⟪w i, T x⟫ = a i * ⟪w i, T (v i)⟫ := by
      intro i
      simp only [x, map_sum, map_smul, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · intro j _ hji; rw [hoff i j (Ne.symm hji), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsq_le : c ^ 2 * (∑ i : Fin (N + 1), (a i) ^ 2) ≤ ‖T x‖ ^ 2 := by
      calc c ^ 2 * (∑ i : Fin (N + 1), (a i) ^ 2)
          = ∑ i : Fin (N + 1), c ^ 2 * (a i) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin (N + 1), (a i * ⟪w i, T (v i)⟫) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [mul_pow, mul_comm ((a i) ^ 2)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hdiag i) 2) (sq_nonneg _)
        _ = ∑ i : Fin (N + 1), ⟪w i, T x⟫ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hinner_i i]
        _ ≤ ‖T x‖ ^ 2 := hbes
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
    exact hsqrt_le
  intro j hj
  exact hN.trans (singularValue_antitone T hj)

/-- Ky Fan inequality for a finite sum of operators:
`singularValue (∑ i ∈ s, A i) (s.card * n) ≤ ∑ i ∈ s, singularValue (A i) n`. -/
lemma singularValue_finset_sum_le {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (s : Finset ι) (A : ι → H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (∑ i ∈ s, A i) (s.card * n) ≤ ∑ i ∈ s, singularValue (A i) n := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact (singularValue_le_opNorm (0 : H₁ →L[ℝ] H₂) 0).trans (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_mul, one_mul, Nat.add_comm]
    calc singularValue (A a + ∑ i ∈ s, A i) (n + s.card * n)
        ≤ singularValue (A a) n + singularValue (∑ i ∈ s, A i) (s.card * n) :=
          singularValue_add_le_add (A a) (∑ i ∈ s, A i) n (s.card * n)
      _ ≤ singularValue (A a) n + ∑ i ∈ s, singularValue (A i) n :=
          add_le_add le_rfl ih

private def greedyPrefix {ι : Type*} (μ : ι → ℝ)
    (hex_max : ∀ F : Finset ι, ∃ m : ι, m ∉ F ∧ ∀ y : ι, y ∉ F → μ y ≤ μ m) :
    (n : ℕ) → {g : Fin n → ι //
      Function.Injective g ∧
      (∀ i j : Fin n, i ≤ j → μ (g j) ≤ μ (g i)) ∧
      (∀ (i : Fin n) (y : ι), (∀ j : Fin n, j < i → y ≠ g j) → μ y ≤ μ (g i))}
  | 0 => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1 =>
    let prev := greedyPrefix μ hex_max n
    ⟨Fin.snoc prev.1 (Classical.choose (hex_max (Finset.univ.image prev.1))), by
      let g := prev.1
      let hginj := prev.2.1
      let hganti := prev.2.2.1
      let hgmax := prev.2.2.2
      let F : Finset ι := Finset.univ.image g
      let m := Classical.choose (hex_max F)
      have hm_spec := Classical.choose_spec (hex_max F)
      have hm_not : ∀ j : Fin n, g j ≠ m := fun j h =>
        hm_spec.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij.symm (hm_not j')
        · intro hij
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij (hm_not i')
        · intro hij
          simp only [Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hginj hij)
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij
          have hj : j = Fin.last n := le_antisymm (Fin.le_last j) hij
          subst hj; exact le_rfl
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hgmax i' m fun k _ => (hm_not k).symm
          · intro hij
            simp only [Fin.snoc_castSucc]
            exact hganti i' j' (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i y
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hy
          simp only [Fin.snoc_last]
          refine hm_spec.2 y ?_
          intro hyF
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyF
          exact hy j.castSucc (Fin.castSucc_lt_last j) (by simp [g])
        · intro hy
          simp only [Fin.snoc_castSucc]
          exact hgmax i' y fun j hj => by
            simpa [g] using hy j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)⟩

/-- Decreasing bijection `ℕ ≃ ι` for any positive function `μ : ι → ℝ` tending to `0`
along `cofinite` on an infinite type `ι`. -/
lemma exists_antitone_equiv_of_tendsto_cofinite {ι : Type*} [Infinite ι]
    {μ : ι → ℝ} (hpos : ∀ m, 0 < μ m) (htend : Tendsto μ cofinite (𝓝 0)) :
    ∃ φ : ℕ ≃ ι, Antitone (μ ∘ φ) := by
  have hfin_ge : ∀ δ > 0, {m : ι | δ ≤ μ m}.Finite := by
    intro δ hδ
    have hev : ∀ᶠ m in cofinite, μ m < δ := by
      have hmem : Set.Iio δ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδ
      exact htend.eventually hmem
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun m hm => ?_
    exact not_lt.mpr hm
  have hex_max : ∀ F : Finset ι, ∃ m : ι, m ∉ F ∧ ∀ y : ι, y ∉ F → μ y ≤ μ m := by
    intro F
    have hcompl_inf : ((F : Set ι)ᶜ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]; exact Set.infinite_univ.sdiff F.finite_toSet
    obtain ⟨m₀, hm₀⟩ := hcompl_inf.nonempty
    have hS_fin : {y : ι | y ∉ F ∧ μ m₀ ≤ μ y}.Finite :=
      (hfin_ge (μ m₀) (hpos m₀)).subset fun y hy => hy.2
    let S : Finset ι := hS_fin.toFinset
    have hS_ne : S.Nonempty := ⟨m₀, hS_fin.mem_toFinset.mpr ⟨hm₀, le_rfl⟩⟩
    obtain ⟨m, hmS, hmax⟩ := S.exists_max_image μ hS_ne
    have hm_mem := hS_fin.mem_toFinset.mp hmS
    refine ⟨m, hm_mem.1, fun y hyF => ?_⟩
    by_cases hy : μ m₀ ≤ μ y
    · exact hmax y (hS_fin.mem_toFinset.mpr ⟨hyF, hy⟩)
    · push Not at hy; exact hy.le.trans hm_mem.2
  -- Check consistency: `greedyPrefix (n + 1)` extends `greedyPrefix n`!
  have hcompat : ∀ (m n : ℕ) (h : m < n),
      (greedyPrefix μ hex_max n).1 ⟨m, h⟩ = (greedyPrefix μ hex_max (m + 1)).1 (Fin.last m) := by
    intro m n h
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
      · rfl
      · have hcast : (⟨m, h⟩ : Fin (k + 1)) = Fin.castSucc ⟨m, hlt⟩ := rfl
        rw [hcast]
        change (Fin.snoc (α := fun _ => ι) (greedyPrefix μ hex_max k).1 _) (Fin.castSucc ⟨m, hlt⟩) = _
        rw [Fin.snoc_castSucc]
        exact ih hlt
  let f : ℕ → ι := fun n => (greedyPrefix μ hex_max (n + 1)).1 (Fin.last n)
  have hf_eq : ∀ (n : ℕ) (i : Fin n), (greedyPrefix μ hex_max n).1 i = f i.1 :=
    fun n i => hcompat i.1 n i.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    let N := max a b + 1
    have haN : a < N := by omega
    have hbN : b < N := by omega
    have h1 := (greedyPrefix μ hex_max N).2.1 (a₁ := ⟨a, haN⟩) (a₂ := ⟨b, hbN⟩)
      (by rw [hf_eq, hf_eq]; exact hab)
    exact congrArg Fin.val h1
  have hf_anti : Antitone (μ ∘ f) := by
    intro a b hab
    let N := b + 1
    have h1 := (greedyPrefix μ hex_max N).2.2.1 ⟨a, by omega⟩ ⟨b, by omega⟩
      (show (⟨a, by omega⟩ : Fin N) ≤ ⟨b, by omega⟩ from hab)
    simpa [hf_eq] using h1
  have hf_surj : Function.Surjective f := by
    intro y
    by_contra hnot
    have hge : ∀ n : ℕ, μ y ≤ μ (f n) := by
      intro n
      have hmax := (greedyPrefix μ hex_max (n + 1)).2.2.2 (Fin.last n) y fun j _ => by
        rw [hf_eq]; intro hy; exact hnot ⟨j.1, hy.symm⟩
      simpa [f] using hmax
    have hrange_sub : Set.range f ⊆ {m : ι | μ y ≤ μ m} := by
      rintro _ ⟨n, rfl⟩; exact hge n
    have hfin := (hfin_ge (μ y) (hpos y)).subset hrange_sub
    exact (Set.infinite_range_of_injective hf_inj) hfin
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

/-- Exact singular values of a positive diagonal operator
`T x = ∑' m, (μ m * ⟪e m, x⟫) • f m` with `μ m > 0` and `Summable μ`. -/
lemma singularValue_diagonal_op {ι H₁ H₂ : Type*} [Infinite ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) (e : ι → H₁) (he : Orthonormal ℝ e)
    (f : ι → H₂) (hf : Orthonormal ℝ f)
    (μ : ι → ℝ) (hμ_pos : ∀ m, 0 < μ m) (hμ_sum : Summable μ)
    (hT : ∀ x : H₁, HasSum (fun m : ι => (μ m * ⟪e m, x⟫) • f m) (T x)) :
    ∃ φ : ℕ ≃ ι, (∀ n : ℕ, singularValue T n = μ (φ n)) ∧
      (∀ q : ℝ, 0 < q → Summable (fun m : ι => (μ m) ^ q) →
        Summable (fun n : ℕ => (singularValue T n) ^ q) ∧
        schattenSum T q = ∑' m : ι, (μ m) ^ q) := by
  obtain ⟨φ, hφ_anti⟩ := exists_antitone_equiv_of_tendsto_cofinite hμ_pos hμ_sum.tendsto_cofinite_zero
  have hsing : ∀ n : ℕ, singularValue T n = μ (φ n) := by
    intro n
    apply le_antisymm
    · -- Upper bound: truncate to the first `n` modes
      let Fn : H₁ →L[ℝ] H₂ :=
        ∑ i ∈ Finset.range n,
          (InnerProductSpace.toDual ℝ H₁ (e (φ i))).smulRight ((μ (φ i)) • f (φ i))
      have hFn_apply : ∀ x : H₁, Fn x = ∑ i ∈ Finset.range n, (μ (φ i) * ⟪e (φ i), x⟫) • f (φ i) := by
        intro x
        rw [clm_finset_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
          smul_smul, mul_comm]
      have hFn_sub : LinearMap.range Fn.toLinearMap ≤
          Submodule.span ℝ (Finset.image (fun i => f (φ i)) (Finset.range n) : Set H₂) := by
        rintro _ ⟨x, rfl⟩
        change Fn x ∈ _
        rw [hFn_apply x]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
      have hFn_fd : FiniteDimensional ℝ (LinearMap.range Fn.toLinearMap) :=
        Submodule.finiteDimensional_of_le hFn_sub
      have hFn_rank : Module.finrank ℝ (LinearMap.range Fn.toLinearMap) ≤ n := by
        calc Module.finrank ℝ (LinearMap.range Fn.toLinearMap)
            ≤ Module.finrank ℝ ↥(Submodule.span ℝ (Finset.image (fun i => f (φ i)) (Finset.range n) : Set H₂)) :=
              Submodule.finrank_mono hFn_sub
          _ ≤ (Finset.image (fun i => f (φ i)) (Finset.range n)).card := by
              have hle := finrank_span_le_card (R := ℝ) (Finset.image (fun i => f (φ i)) (Finset.range n) : Set H₂)
              have htf : ((Finset.image (fun i => f (φ i)) (Finset.range n) : Set H₂).toFinset) =
                  Finset.image (fun i => f (φ i)) (Finset.range n) := by ext x; simp
              rwa [htf] at hle
          _ ≤ (Finset.range n).card := Finset.card_image_le
          _ = n := Finset.card_range n
      refine (singularValue_le_opNorm_sub hFn_fd hFn_rank).trans ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (hμ_pos (φ n)).le fun x => ?_
      -- `(T - Fn) x` is the limit of finite sums over `t \ Finset.range n`
      have hT_nat : HasSum (fun i : ℕ => (μ (φ i) * ⟪e (φ i), x⟫) • f (φ i)) (T x) :=
        (φ.hasSum_iff).mpr (hT x)
      have hdiff_lim : Tendsto (fun t : Finset ℕ =>
          ‖∑ i ∈ t, (μ (φ i) * ⟪e (φ i), x⟫) • f (φ i) - Fn x‖) atTop (𝓝 ‖(T - Fn) x‖) := by
        have h1 : Tendsto (fun t : Finset ℕ =>
            (∑ i ∈ t, (μ (φ i) * ⟪e (φ i), x⟫) • f (φ i)) - Fn x) atTop (𝓝 (T x - Fn x)) :=
          Filter.Tendsto.sub hT_nat tendsto_const_nhds
        exact h1.norm
      refine le_of_tendsto hdiff_lim ?_
      filter_upwards [eventually_ge_atTop (Finset.range n)] with t ht
      rw [hFn_apply x, ← Finset.sum_sdiff ht, add_sub_cancel_right]
      have hsq : ‖∑ i ∈ t \ Finset.range n, (μ (φ i) * ⟪e (φ i), x⟫) • f (φ i)‖ ^ 2 ≤
          (μ (φ n) * ‖x‖) ^ 2 := by
        have hfor : Orthonormal ℝ (fun i : ℕ => f (φ i)) := hf.comp φ φ.injective
        have heor : Orthonormal ℝ (fun i : ℕ => e (φ i)) := he.comp φ φ.injective
        rw [norm_sq_sum_orthonormal (t \ Finset.range n) hfor]
        calc ∑ i ∈ t \ Finset.range n, (μ (φ i) * ⟪e (φ i), x⟫) ^ 2
            ≤ ∑ i ∈ t \ Finset.range n, (μ (φ n)) ^ 2 * ⟪e (φ i), x⟫ ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hni : n ≤ i := by
                have := (Finset.mem_sdiff.mp hi).2
                rw [Finset.mem_range] at this; omega
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hμ_pos (φ i)).le (hφ_anti hni) 2) (sq_nonneg _)
          _ = (μ (φ n)) ^ 2 * ∑ i ∈ t \ Finset.range n, ⟪e (φ i), x⟫ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (μ (φ n)) ^ 2 * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (bessel_finset (t \ Finset.range n) heor x) (sq_nonneg _)
          _ = (μ (φ n) * ‖x‖) ^ 2 := by ring
      nlinarith [norm_nonneg (∑ i ∈ t \ Finset.range n, (μ (φ i) * ⟪e (φ i), x⟫) • f (φ i)),
        mul_nonneg (hμ_pos (φ n)).le (norm_nonneg x)]
    · -- Lower bound: apply `singularValue_ge_of_orthonormal_lower` on `{e (φ 0), ..., e (φ n)}`
      let v : Fin (n + 1) → H₁ := fun i => e (φ i.1)
      let w : Fin (n + 1) → H₂ := fun i => f (φ i.1)
      have hv : Orthonormal ℝ v := he.comp (fun i : Fin (n + 1) => φ i.1)
        (fun i j h => Fin.ext (φ.injective h))
      have hw : Orthonormal ℝ w := hf.comp (fun i : Fin (n + 1) => φ i.1)
        (fun i j h => Fin.ext (φ.injective h))
      have hTv : ∀ j : Fin (n + 1), T (v j) = μ (φ j.1) • w j := by
        intro j
        have hsum_j := hT (v j)
        have hsingle : HasSum (fun m : ι => (μ m * ⟪e m, v j⟫) • f m) (μ (φ j.1) • w j) := by
          have hs := hasSum_single (f := fun m : ι => (μ m * ⟪e m, v j⟫) • f m) (φ j.1) fun m hm => by
            have h0 : ⟪e m, v j⟫ = 0 := he.2 hm
            simp [h0]
          have hval : (μ (φ j.1) * ⟪e (φ j.1), v j⟫) • f (φ j.1) = μ (φ j.1) • w j := by
            change (μ (φ j.1) * ⟪e (φ j.1), e (φ j.1)⟫) • f (φ j.1) = μ (φ j.1) • f (φ j.1)
            rw [inner_orthonormal_self he (φ j.1), mul_one]
          rwa [hval] at hs
        exact hsum_j.unique hsingle
      have hinner_vw : ∀ i j : Fin (n + 1), ⟪w i, T (v j)⟫ = if i = j then μ (φ j.1) else 0 := by
        intro i j
        rw [hTv j, real_inner_smul_right]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, inner_orthonormal_self hw i, mul_one]
        · rw [ite_eq_right hij, hw.2 hij, mul_zero]
      exact singularValue_ge_of_biorthonormal_diag T (hμ_pos (φ n)).le v hv w hw
        (fun i j hij => by rw [hinner_vw i j, ite_eq_right hij])
        (fun i => by rw [hinner_vw i i, ite_eq_left rfl]; exact hφ_anti (Nat.lt_succ_iff.mp i.2)) n le_rfl
  refine ⟨φ, hsing, fun q _hq hsum_q => ?_⟩
  have hrew : (fun n : ℕ => (singularValue T n) ^ q) = fun n => (μ (φ n)) ^ q := by
    ext n; rw [hsing n]
  rw [hrew]
  refine ⟨(φ.summable_iff (f := fun m => (μ m) ^ q)).mpr hsum_q, ?_⟩
  unfold schattenSum
  rw [hrew]
  exact φ.tsum_eq (fun m => (μ m) ^ q)

/-! ## Section 2: Box volumes, `essSupArea`, and box diagonalization -/

/-- Volume of an open box `openBox a b` in `ℝ^k`. -/
lemma volume_openBox {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    volume (openBox a b) = ENNReal.ofReal (∏ i : Fin k, (b i - a i)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let P : Set (Fin k → ℝ) := Set.univ.pi fun i => Set.Ioo (a i) (b i)
  have hpre : ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm) ⁻¹' P = openBox a b := by
    ext y; simp [P, openBox]
  rw [← hpre, hmp.measure_preimage_equiv P, volume_pi_pi]
  have hprod_eq : ∏ i : Fin k, volume (Set.Ioo (a i) (b i)) =
      ∏ i : Fin k, ENNReal.ofReal (b i - a i) :=
    Finset.prod_congr rfl fun i _ => Real.volume_Ioo
  rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (hab i).le]

lemma sectionAt_boxSlab_of_mem {k : ℕ} {l t : ℝ} (ht : t ∈ Set.Ioo (-1) (l + 1))
    (a b : Fin k → ℝ) :
    sectionAt (boxSlab l a b) t = openBox a b := by
  ext y; simp [sectionAt, boxSlab, ht.1, ht.2]

lemma sectionArea_boxSlab {k : ℕ} {l t : ℝ} (ht : t ∈ Set.Ioo (-1) (l + 1))
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    sectionArea (boxSlab l a b) t = ∏ i : Fin k, (b i - a i) := by
  unfold sectionArea
  rw [sectionAt_boxSlab_of_mem ht a b, volume_openBox hab,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hab i).le)]

lemma essSupArea_boxSlab {k : ℕ} {l : ℝ} (hl : 0 < l)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    essSupArea l (boxSlab l a b) = ∏ i : Fin k, (b i - a i) := by
  unfold essSupArea
  have hμ_ne : volume.restrict (Set.Ioo (0 : ℝ) l) ≠ 0 := by
    intro h0
    have hvol : (volume.restrict (Set.Ioo (0 : ℝ) l)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at hvol
    exact (ENNReal.ofReal_pos.mpr hl).ne' hvol
  have : NeZero (volume.restrict (Set.Ioo (0 : ℝ) l)) := ⟨hμ_ne⟩
  have hae : (fun t : ℝ => volume (sectionAt (boxSlab l a b) t)) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      fun _ => ENNReal.ofReal (∏ i : Fin k, (b i - a i)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    dsimp only
    rw [sectionAt_boxSlab_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩ a b, volume_openBox hab]
  rw [essSup_congr_ae hae, essSup_const _ hμ_ne,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hab i).le)]

/-- Summability of `j ↦ (gFunc E l (boxFreq a b j)) ^ q` for any box and any `q > 0`. -/
lemma summable_gFunc_boxFreq_rpow {k : ℕ} {E l q : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Summable (fun j : Fin k → ℕ => (gFunc E l (boxFreq a b j)) ^ q) := by
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  set α : ℝ := (l / 2) * q
  have hα : 0 < α := by positivity
  -- Use `exp (-α r) ≤ C₁ / (1 + r²) ^ k` via Taylor term `(α r)^(2k) / (2k)! ≤ exp (α r)`
  have hpoly_exp : ∀ r : ℝ, 0 ≤ r →
      (1 + r ^ 2) ^ k * Real.exp (-α * r) ≤ (2 : ℝ) ^ k * (1 + ((2 * k).factorial : ℝ) / α ^ (2 * k)) := by
    intro r hr
    have hexp_pos : 0 < Real.exp (α * r) := Real.exp_pos _
    have hpow_le : (α * r) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp (α * r) :=
      Real.pow_div_factorial_le_exp (α * r) (by positivity) (2 * k)
    have hr2k_le : r ^ (2 * k) ≤ (((2 * k).factorial : ℝ) / α ^ (2 * k)) * Real.exp (α * r) := by
      have h1 : α ^ (2 * k) * r ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * Real.exp (α * r) := by
        have h0 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ))).mp hpow_le
        rw [mul_pow] at h0; linarith
      have h2 := (le_div_iff₀' (by positivity : (0 : ℝ) < α ^ (2 * k))).mpr h1
      simpa [div_mul_eq_mul_div, mul_comm] using h2
    have h1_le_exp : 1 ≤ Real.exp (α * r) := Real.one_le_exp (by positivity)
    have h1pr : (1 + r ^ 2) ^ k ≤ (2 : ℝ) ^ k * (1 + r ^ (2 * k)) := by
      by_cases hr1 : r ≤ 1
      · have hle2 : 1 + r ^ 2 ≤ 2 := by nlinarith
        calc (1 + r ^ 2) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) hle2 k
          _ ≤ 2 ^ k * (1 + r ^ (2 * k)) := by
              nlinarith [pow_nonneg hr (2 * k), pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
      · push Not at hr1
        have hle : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        calc (1 + r ^ 2) ^ k ≤ (2 * r ^ 2) ^ k := pow_le_pow_left₀ (by positivity) hle k
          _ = 2 ^ k * r ^ (2 * k) := by rw [mul_pow, ← pow_mul]
          _ ≤ 2 ^ k * (1 + r ^ (2 * k)) := by
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
    have hprod_exp : Real.exp (α * r) * Real.exp (-α * r) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc (1 + r ^ 2) ^ k * Real.exp (-α * r)
        ≤ (2 ^ k * (1 + r ^ (2 * k))) * Real.exp (-α * r) :=
          mul_le_mul_of_nonneg_right h1pr (Real.exp_pos _).le
      _ ≤ (2 ^ k * (Real.exp (α * r) + (((2 * k).factorial : ℝ) / α ^ (2 * k)) * Real.exp (α * r))) *
            Real.exp (-α * r) := by
          gcongr
      _ = 2 ^ k * (1 + ((2 * k).factorial : ℝ) / α ^ (2 * k)) * (Real.exp (α * r) * Real.exp (-α * r)) := by
          ring
      _ = 2 ^ k * (1 + ((2 * k).factorial : ℝ) / α ^ (2 * k)) := by rw [hprod_exp, mul_one]
  set M : ℝ := C ^ q * (2 ^ k * (1 + ((2 * k).factorial : ℝ) / α ^ (2 * k)))
  refine Summable.of_nonneg_of_le
    (fun j => Real.rpow_nonneg (gFunc_pos hl hE (boxFreq_nonneg a b j)).le q)
    (fun j => ?_) ((summable_inv_one_add_boxFreq_pow hab).mul_left M)
  set r := boxFreq a b j
  have hr : 0 ≤ r := boxFreq_nonneg a b j
  have h1 : (gFunc E l r) ^ q ≤ C ^ q * Real.exp (-α * r) := by
    calc (gFunc E l r) ^ q ≤ (C * Real.exp (-(l / 2) * r)) ^ q :=
          Real.rpow_le_rpow (gFunc_pos hl hE hr).le (hC r hr) hq.le
      _ = C ^ q * (Real.exp (-(l / 2) * r)) ^ q := Real.mul_rpow hC_pos.le (Real.exp_pos _).le
      _ = C ^ q * Real.exp (-α * r) := by rw [← Real.exp_mul]; congr 2; dsimp [α]; ring
  have h2 : Real.exp (-α * r) ≤ (2 ^ k * (1 + ((2 * k).factorial : ℝ) / α ^ (2 * k))) * ((1 + r ^ 2) ^ k)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + r ^ 2) ^ k), mul_comm]
    exact hpoly_exp r hr
  calc (gFunc E l r) ^ q ≤ C ^ q * Real.exp (-α * r) := h1
    _ ≤ C ^ q * ((2 ^ k * (1 + ((2 * k).factorial : ℝ) / α ^ (2 * k))) * ((1 + r ^ 2) ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M * ((1 + r ^ 2) ^ k)⁻¹ := by dsimp [M]; ring

lemma memLp_boxSine_indicator {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (j : Fin k → ℕ) :
    MemLp ((openBox a b).indicator (boxSine a b j)) 2 (volume : Measure (Euc k)) := by
  have hbox_fin : volume (openBox a b) < ⊤ := by
    rw [volume_openBox hab]; exact ENNReal.ofReal_lt_top
  refine (memLp_indicator_const 2 (measurableSet_openBox a b).nullMeasurableSet
    (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) (Or.inr hbox_fin.ne)).mono'
    ((contDiff_boxSine a b j).continuous.aestronglyMeasurable.indicator (measurableSet_openBox a b)) ?_
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ openBox a b
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.norm_eq_abs]
    exact abs_boxSine_le a b j y
  · simp [hy]

/-- Product sine mode `boxSine a b j` embedded in `L2Section k (openBox a b)`. -/
def boxSineL2 {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (j : Fin k → ℕ) :
    L2Section k (openBox a b) :=
  ⟨(memLp_boxSine_indicator hab j).toLp _, by
    show ∀ᵐ y ∂volume, y ∉ openBox a b → ((memLp_boxSine_indicator hab j).toLp _ : Euc k → ℝ) y = 0
    filter_upwards [MemLp.coeFn_toLp (memLp_boxSine_indicator hab j)] with y hy hnot
    rw [hy, Set.indicator_of_notMem hnot]⟩

lemma boxSineL2_coeFn {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (j : Fin k → ℕ) :
    ((boxSineL2 hab j : L2Section k (openBox a b)) : Euc k → ℝ) =ᵐ[volume]
      (openBox a b).indicator (boxSine a b j) :=
  MemLp.coeFn_toLp (memLp_boxSine_indicator hab j)

lemma orthonormal_boxSineL2 {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Orthonormal ℝ (boxSineL2 hab) := by
  have hinner : ∀ j m : Fin k → ℕ, ⟪boxSineL2 hab j, boxSineL2 hab m⟫ = if j = m then 1 else 0 := by
    intro j m
    rw [inner_L2Section_eq, ← integral_boxSine_mul hab j m,
      ← integral_indicator (measurableSet_openBox a b)]
    refine integral_congr_ae ?_
    filter_upwards [boxSineL2_coeFn hab j, boxSineL2_coeFn hab m] with y hj hm
    rw [hj, hm]
    by_cases hy : y ∈ openBox a b <;> simp [hy]
  refine ⟨fun j => ?_, fun {j m} hjm => by change ⟪boxSineL2 hab j, boxSineL2 hab m⟫ = 0; rw [hinner j m, ite_eq_right hjm]⟩
  have hsq : ‖boxSineL2 hab j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner j j, ite_eq_left rfl]
  nlinarith [norm_nonneg (boxSineL2 hab j)]

lemma inner_boxSineL2_toL2Section {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (j : Fin k → ℕ) (f : TestFnPlane k (openBox a b)) :
    ⟪boxSineL2 hab j, toL2Section f⟫ = boxCoeff a b f.toFun j := by
  rw [inner_L2Section_eq]
  unfold boxCoeff
  rw [← integral_indicator (measurableSet_openBox a b)]
  refine integral_congr_ae ?_
  filter_upwards [boxSineL2_coeFn hab j, toL2Section_coeFn f] with y hj hf
  rw [hj, hf]
  by_cases hy : y ∈ openBox a b
  · simp [hy, mul_comm]
  · simp [hy]

/-- Transport `L2Section k S₁` to `L2Section k S₂` when `S₁ = S₂`. -/
def l2SectionCast {k : ℕ} {S₁ S₂ : Set (Euc k)} (h : S₁ = S₂) :
    L2Section k S₁ ≃ₗᵢ[ℝ] L2Section k S₂ :=
  { toFun := fun x => ⟨x.1, h ▸ x.2⟩
    invFun := fun y => ⟨y.1, h.symm ▸ y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }

/-- Exact diagonal representation of `transmissionOp k E l (boxSlab l a b)` in the
`boxSine` orthonormal basis! -/
lemma box_transmissionOp_hasSum {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    let O := boxSlab l a b
    let e0 : (Fin k → ℕ) → L2Section k (sectionAt O 0) :=
      fun j => l2SectionCast (sectionAt_boxSlab_zero hl a b).symm (boxSineL2 hab j)
    let el : (Fin k → ℕ) → L2Section k (sectionAt O l) :=
      fun j => l2SectionCast (sectionAt_boxSlab_top hl a b).symm (boxSineL2 hab j)
    Orthonormal ℝ e0 ∧ Orthonormal ℝ el ∧
    ∀ x : L2Section k (sectionAt O 0),
      HasSum (fun j : Fin k → ℕ => (gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j)
        (transmissionOp k E l O x) := by
  intro O e0 el
  have hO := isBoundedOpenSlab_boxSlab hl hab
  have he0 : Orthonormal ℝ e0 := by
    refine ⟨fun j => by simp [e0, (orthonormal_boxSineL2 hab).1 j], fun {i j} hij => ?_⟩
    exact (orthonormal_boxSineL2 hab).2 hij
  have hel : Orthonormal ℝ el := by
    refine ⟨fun j => by simp [el, (orthonormal_boxSineL2 hab).1 j], fun {i j} hij => ?_⟩
    exact (orthonormal_boxSineL2 hab).2 hij
  have hsum_g : Summable (fun j : Fin k → ℕ => gFunc E l (boxFreq a b j)) := by
    simpa using summable_gFunc_boxFreq_rpow hl hE one_pos hab
  -- Construct the diagonal CLM `S x = ∑' j, (g_j * ⟪e0 j, x⟫) • el j`
  have hterm_sum : ∀ x : L2Section k (sectionAt O 0),
      Summable (fun j : Fin k → ℕ => (gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j) := by
    intro x
    refine Summable.of_norm_bounded (hsum_g.mul_right ‖x‖) fun j => ?_
    rw [norm_smul, hel.1 j, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (gFunc_pos hl hE (boxFreq_nonneg a b j))]
    refine mul_le_mul_of_nonneg_left ?_ (gFunc_pos hl hE (boxFreq_nonneg a b j)).le
    calc |⟪e0 j, x⟫| ≤ ‖e0 j‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [he0.1 j, one_mul]
  let S : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l) :=
    LinearMap.mkContinuous
      { toFun := fun x => ∑' j : Fin k → ℕ, (gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j
        map_add' := fun x y => by
          have hrew : (fun j : Fin k → ℕ => (gFunc E l (boxFreq a b j) * ⟪e0 j, x + y⟫) • el j) =
              fun j => (gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j +
                (gFunc E l (boxFreq a b j) * ⟪e0 j, y⟫) • el j := by
            funext j; rw [inner_add_right, mul_add, add_smul]
          rw [hrew, (hterm_sum x).tsum_add (hterm_sum y)]
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          have hrew : (fun j : Fin k → ℕ => (gFunc E l (boxFreq a b j) * ⟪e0 j, c • x⟫) • el j) =
              fun j => c • ((gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j) := by
            funext j; rw [inner_L2Section_smul_right, smul_smul]; congr 1; ring
          rw [hrew, ((hterm_sum x).hasSum.const_smul c).tsum_eq] }
      (∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j))
      (fun x => by
        have hsn : Summable (fun j : Fin k → ℕ => ‖(gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
            rw [norm_smul, hel.1 j, mul_one, Real.norm_eq_abs, abs_mul,
              abs_of_pos (gFunc_pos hl hE (boxFreq_nonneg a b j))]
            exact mul_le_mul_of_nonneg_left
              (by simpa [he0.1 j] using abs_real_inner_le_norm (e0 j) x)
              (gFunc_pos hl hE (boxFreq_nonneg a b j)).le) (hsum_g.mul_right ‖x‖)
        calc ‖∑' j : Fin k → ℕ, (gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j‖
            ≤ ∑' j : Fin k → ℕ, ‖(gFunc E l (boxFreq a b j) * ⟪e0 j, x⟫) • el j‖ :=
              norm_tsum_le_tsum_norm hsn
          _ ≤ ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * ‖x‖ :=
              Summable.tsum_le_tsum (fun j => by
                rw [norm_smul, hel.1 j, mul_one, Real.norm_eq_abs, abs_mul,
                  abs_of_pos (gFunc_pos hl hE (boxFreq_nonneg a b j))]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [he0.1 j] using abs_real_inner_le_norm (e0 j) x)
                  (gFunc_pos hl hE (boxFreq_nonneg a b j)).le) hsn (hsum_g.mul_right ‖x‖)
          _ = (∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j)) * ‖x‖ := tsum_mul_right)
  -- Show `S = transmissionOp k E l O` by testing on `TestFnPlane`!
  have hST : S = transmissionOp k E l O := by
    have hS0_open : IsOpen (sectionAt O 0) := by
      rw [sectionAt_boxSlab_zero hl a b]; exact isOpen_openBox a b
    have hSl_open : IsOpen (sectionAt O l) := by
      rw [sectionAt_boxSlab_top hl a b]; exact isOpen_openBox a b
    refine clm_ext_on_testFnPlane hS0_open fun f => ?_
    apply ext_inner_left ℝ
    intro y
    have hclm := clm_ext_on_testFnPlane hSl_open
      (A := InnerProductSpace.toDual ℝ _ (S (toL2Section f)))
      (B := InnerProductSpace.toDual ℝ _ (transmissionOp k E l O (toL2Section f)))
      fun g => by
        simp only [InnerProductSpace.toDual_apply_apply]
        rw [real_inner_comm (toL2Section g) (S (toL2Section f)),
          real_inner_comm (toL2Section g) (transmissionOp k E l O (toL2Section f))]
        let f' : TestFnPlane k (openBox a b) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by simpa [O, sectionAt_boxSlab_zero hl] using f.tsupport_subset⟩
        let g' : TestFnPlane k (openBox a b) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by simpa [O, sectionAt_boxSlab_top hl] using g.tsupport_subset⟩
        have hLHS : ⟪toL2Section g, S (toL2Section f)⟫ =
            ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxCoeff a b f'.toFun j * boxCoeff a b g'.toFun j := by
          have hs := (hterm_sum (toL2Section f)).hasSum.map (innerSL ℝ (toL2Section g))
            (innerSL ℝ (toL2Section g)).continuous
          change (innerSL ℝ (toL2Section g)) (∑' j : Fin k → ℕ, (gFunc E l (boxFreq a b j) * ⟪e0 j, toL2Section f⟫) • el j) = _
          rw [← hs.tsum_eq]
          refine tsum_congr fun j => ?_
          simp only [Function.comp_apply, innerSL_apply_apply, inner_L2Section_smul_right]
          have hc1 : ⟪e0 j, toL2Section f⟫ = boxCoeff a b f'.toFun j := by
            change ⟪boxSineL2 hab j, toL2Section f'⟫ = boxCoeff a b f'.toFun j
            exact inner_boxSineL2_toL2Section hab j f'
          have hc2 : ⟪toL2Section g, el j⟫ = boxCoeff a b g'.toFun j := by
            rw [real_inner_comm]
            change ⟪boxSineL2 hab j, toL2Section g'⟫ = boxCoeff a b g'.toFun j
            exact inner_boxSineL2_toL2Section hab j g'
          rw [hc1, hc2]
        have hRHS : ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
            ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxCoeff a b f'.toFun j * boxCoeff a b g'.toFun j := by
          rw [transmissionOp_inner_eq_endPairing hk hl hE hO f g]
          exact box_endPairing_eq_tsum hl hE hab f' g'
        rw [hLHS, hRHS]
    have hy := congrArg (fun φ : L2Section k (sectionAt O l) →L[ℝ] ℝ => φ y) hclm
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hy
  refine ⟨he0, hel, fun x => ?_⟩
  rw [← hST]
  exact (hterm_sum x).hasSum

/-- Exact singular values and Schatten power sum of `transmissionOp k E l (boxSlab l a b)`. -/
lemma box_transmissionOp_schattenSum {k : ℕ} (hk : 1 ≤ k) {E l q : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Summable (fun n : ℕ => (singularValue (transmissionOp k E l (boxSlab l a b)) n) ^ q) ∧
    schattenSum (transmissionOp k E l (boxSlab l a b)) q =
      ∑' j : Fin k → ℕ, (gFunc E l (boxFreq a b j)) ^ q := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨he0, hel, hhas⟩ := box_transmissionOp_hasSum hk hl hE hab
  have hsum1 : Summable (fun j : Fin k → ℕ => gFunc E l (boxFreq a b j)) := by
    simpa using summable_gFunc_boxFreq_rpow hl hE one_pos hab
  obtain ⟨φ, _, hsch⟩ := singularValue_diagonal_op (transmissionOp k E l (boxSlab l a b))
    _ he0 _ hel (fun j => gFunc E l (boxFreq a b j))
    (fun j => gFunc_pos hl hE (boxFreq_nonneg a b j)) hsum1 hhas
  exact hsch q hq (summable_gFunc_boxFreq_rpow hl hE hq hab)

/-- Strict positivity of `freeSchattenConst k E l q` for `l > 0`, `E < π²/l²`, `q > 0`. -/
lemma freeSchattenConst_pos {k : ℕ} {l E q : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q) :
    0 < freeSchattenConst k E l q := by
  unfold freeSchattenConst
  have hpref : 0 < (2 * Real.pi) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  refine mul_pos hpref ?_
  have hcont : Continuous (fun ξ : Euc k => (gFunc E l ‖ξ‖) ^ q) :=
    ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun _ => norm_nonneg _).rpow_const
      fun ξ => Or.inl (gFunc_pos hl hE (norm_nonneg ξ)).ne'
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  have hα : 0 < (l / 2) * q := by positivity
  -- Integrability of `ξ ↦ exp(-c ‖ξ‖)` via product of 1D exponentials
  have hint_exp : Integrable (fun ξ : Euc k => Real.exp (-((l / 2) * q) * ‖ξ‖)) := by
    set β : ℝ := ((l / 2) * q) / ((k : ℝ) + 1)
    have hβ : 0 < β := by positivity
    have h1d : Integrable (fun t : ℝ => Real.exp (-β * |t|)) := by
      have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-β * |t|)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).congr_fun
          (fun t ht => by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi
      have hIic : IntegrableOn (fun t : ℝ => Real.exp (-β * |t|)) (Set.Iic 0) :=
        (integrableOn_exp_mul_Iic hβ 0).congr_fun
          (fun t ht => by dsimp only; rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hIic.union hIoi
    have hprod_pi : Integrable (fun x : Fin k → ℝ => ∏ i : Fin k, Real.exp (-β * |x i|)) :=
      Integrable.fintype_prod (f := fun (_ : Fin k) (t : ℝ) => Real.exp (-β * |t|)) fun _ => h1d
    have hprod_euc : Integrable (fun ξ : Euc k => ∏ i : Fin k, Real.exp (-β * |ξ i|)) :=
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurableEmbedding).mpr hprod_pi
    refine Integrable.mono' hprod_euc
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ i : Fin k, |ξ i| ≤ ((k : ℝ) + 1) * ‖ξ‖ := by
      calc ∑ i : Fin k, |ξ i|
          ≤ ∑ _i : Fin k, ‖ξ‖ := Finset.sum_le_sum fun i _ => by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
        _ = (k : ℝ) * ‖ξ‖ := by simp
        _ ≤ ((k : ℝ) + 1) * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
    rw [← Finset.mul_sum]
    have hmul : β * (((k : ℝ) + 1) * ‖ξ‖) = ((l / 2) * q) * ‖ξ‖ := by
      dsimp only [β]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hβ.le]
  have hint : Integrable (fun ξ : Euc k => (gFunc E l ‖ξ‖) ^ q) := by
    refine Integrable.mono' (hint_exp.const_mul (C ^ q)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (gFunc_pos hl hE (norm_nonneg ξ)).le q)]
    calc (gFunc E l ‖ξ‖) ^ q ≤ (C * Real.exp (-(l / 2) * ‖ξ‖)) ^ q :=
          Real.rpow_le_rpow (gFunc_pos hl hE (norm_nonneg ξ)).le (hC ‖ξ‖ (norm_nonneg ξ)) hq.le
      _ = C ^ q * (Real.exp (-(l / 2) * ‖ξ‖)) ^ q := Real.mul_rpow hC_pos.le (Real.exp_pos _).le
      _ = C ^ q * Real.exp (-((l / 2) * q) * ‖ξ‖) := by rw [← Real.exp_mul]; congr 2; ring
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun ξ => Real.rpow_nonneg (gFunc_pos hl hE (norm_nonneg ξ)).le q)
    (Real.rpow_pos_of_pos (gFunc_pos hl hE (norm_nonneg (0 : Euc k))) q).ne'

/-! ## Section 3: Part 1 — Sharpness of the Schatten constants -/

lemma sharpness_part1 {k : ℕ} (hk : 1 ≤ k) {l E q ε : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q) (hε : 0 < ε) :
    ∃ O : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧
      0 < essSupArea l O ∧
      essSupArea l O = Real.sqrt (sectionArea O 0 * sectionArea O l) ∧
      (1 - ε) * essSupArea l O * freeSchattenConst k E l q <
        schattenSum (transmissionOp k E l O) q := by
  have hconst_pos := freeSchattenConst_pos (k := k) hl hE hq
  have hlim := EulerTail.cube_riemann_sum_tendsto hk hl hE hq
  have hlt_lim : (1 - ε) * freeSchattenConst k E l q < freeSchattenConst k E l q := by
    nlinarith
  have hev := (tendsto_order.mp hlim).1 ((1 - ε) * freeSchattenConst k E l q) hlt_lim
  obtain ⟨R, hR_lt, hR_pos⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
  let a : Fin k → ℝ := fun _ => 0
  let b : Fin k → ℝ := fun _ => R
  have hab : ∀ i : Fin k, a i < b i := fun _ => hR_pos
  let O := boxSlab l a b
  have hO := isBoundedOpenSlab_boxSlab hl hab
  have hprod : ∏ i : Fin k, (b i - a i) = R ^ k := by simp [a, b]
  have hess : essSupArea l O = R ^ k := by rw [essSupArea_boxSlab hl hab, hprod]
  have hA0 : sectionArea O 0 = R ^ k := by
    rw [sectionArea_boxSlab ⟨by norm_num, by linarith⟩ hab, hprod]
  have hAl : sectionArea O l = R ^ k := by
    rw [sectionArea_boxSlab ⟨by linarith, by linarith⟩ hab, hprod]
  refine ⟨O, hO, by rw [hess]; positivity, ?_, ?_⟩
  · rw [hess, hA0, hAl, Real.sqrt_mul_self (by positivity)]
  · rw [hess]
    have hsch := (box_transmissionOp_schattenSum hk hl hE hq hab).2
    have hfreq : ∀ j : Fin k → ℕ,
        boxFreq a b j = Real.pi * Real.sqrt (∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2) / R := by
      intro j
      unfold boxFreq
      simp only [a, b, sub_zero]
      have hrew : ∑ i : Fin k, (Real.pi * ((j i + 1 : ℕ) : ℝ) / R) ^ 2 =
          (Real.pi / R) ^ 2 * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), div_mul_eq_mul_div]
    simp_rw [hfreq] at hsch
    rw [hsch]
    have hmul := mul_lt_mul_of_pos_left hR_lt (pow_pos hR_pos k)
    have hcancel : R ^ k * R ^ (-(k : ℝ)) = 1 := by
      rw [← Real.rpow_natCast R k, ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    have hlhs : R ^ k * ((1 - ε) * freeSchattenConst k E l q) =
        (1 - ε) * R ^ k * freeSchattenConst k E l q := by ring
    have hrhs : R ^ k * (R ^ (-(k : ℝ)) *
        ∑' j : Fin k → ℕ, (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2) / R)) ^ q) =
        ∑' j : Fin k → ℕ, (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2) / R)) ^ q := by
      rw [← mul_assoc, hcancel, one_mul]
    linarith

/-! ## Section 4: Smooth splitting & disjoint-union decomposition of `transmissionOp` -/

/-- On a finite disjoint union of open sets `⋃ r : Fin N, U r`, any smooth compactly supported
function `h` with `tsupport h ⊆ ⋃ r, U r` splits smoothly as `h = ∑ r, (U r).indicator h`,
with each piece `ContDiff ℝ ∞`, `HasCompactSupport`, and `tsupport ⊆ U r`. -/
private lemma smooth_indicator_disjoint_open {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} {U : Fin N → Set X} (hU_open : ∀ r, IsOpen (U r))
    (hU_disj : Pairwise fun r s => Disjoint (U r) (U s))
    {h : X → ℝ} (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h) (hh_cs : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ ⋃ r : Fin N, U r) (r : Fin N) :
    ContDiff ℝ (∞ : WithTop ℕ∞) ((U r).indicator h) ∧
    HasCompactSupport ((U r).indicator h) ∧
    tsupport ((U r).indicator h) ⊆ U r := by
  have hts : tsupport ((U r).indicator h) ⊆ U r := by
    intro x hx
    have hsupp_sub : Function.support ((U r).indicator h) ⊆ Function.support h := fun y hy => by
      by_contra h0; exact hy (by simp [Set.indicator, Function.notMem_support.mp h0])
    have hx_h : x ∈ tsupport h := closure_mono hsupp_sub hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hh_sub hx_h)
    by_cases hrs : s = r
    · subst hrs; exact hs
    · exfalso
      have hdisj : Disjoint (U s) (Function.support ((U r).indicator h)) := by
        rw [Set.disjoint_left]
        intro y hyS hySup
        have hyU : y ∈ U r := by
          by_contra hnot; exact hySup (Set.indicator_of_notMem hnot h)
        exact Set.disjoint_left.mp (hU_disj hrs) hyS hyU
      have hnot_cl : x ∉ tsupport ((U r).indicator h) := by
        rw [tsupport, _root_.mem_closure_iff]
        push Not
        exact ⟨U s, hU_open s, hs, by
          ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 => Set.disjoint_left.mp hdisj h1 h2⟩
      exact hnot_cl hx
  have hcs : HasCompactSupport ((U r).indicator h) :=
    HasCompactSupport.of_support_subset_isCompact hh_cs fun y hy =>
      subset_tsupport h (by by_contra h0; exact hy (by simp [Set.indicator, Function.notMem_support.mp h0]))
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) ((U r).indicator h) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U r
    · have hev : (U r).indicator h =ᶠ[𝓝 x] h := by
        filter_upwards [(hU_open r).mem_nhds hx] with y hy
        exact Set.indicator_of_mem hy h
      exact (hh_cd.contDiffAt).congr_of_eventuallyEq hev
    · have hx_not : x ∉ tsupport ((U r).indicator h) := fun hm => hx (hts hm)
      have hev : (U r).indicator h =ᶠ[𝓝 x] (0 : X → ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hcd, hcs, hts⟩

private lemma sum_indicator_disjoint_open {X : Type*} [TopologicalSpace X] {N : ℕ} {U : Fin N → Set X}
    (hU_disj : Pairwise fun r s => Disjoint (U r) (U s))
    {h : X → ℝ} (hh_sub : tsupport h ⊆ ⋃ r : Fin N, U r) (x : X) :
    ∑ r : Fin N, (U r).indicator h x = h x := by
  by_cases hx : x ∈ ⋃ r : Fin N, U r
  · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    rw [Finset.sum_eq_single r]
    · exact Set.indicator_of_mem hr h
    · intro s _ hsr
      exact Set.indicator_of_notMem (fun hs => Set.disjoint_left.mp (hU_disj hsr) hs hr) h
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
  · have h0 : h x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hh_sub hm))
    rw [h0]
    refine Finset.sum_eq_zero fun r _ => ?_
    exact Set.indicator_of_notMem (fun hr => hx (Set.mem_iUnion.mpr ⟨r, hr⟩)) h

/-- If `O₁ ⊆ O₂` are bounded open slabs with the SAME interior `slabInterior l O₁ = slabInterior l O₂`,
then `transmissionOp k E l O₁ = restrictedTransmissionOp k E l O₁ O₂ hsub`. -/
lemma transmissionOp_eq_restricted_of_same_interior {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O₁ O₂ : Set (SlabPoint k)}
    (hO₁ : IsBoundedOpenSlab k l O₁) (hO₂ : IsBoundedOpenSlab k l O₂)
    (hsub : O₁ ⊆ O₂) (hG : slabInterior l O₁ = slabInterior l O₂) :
    transmissionOp k E l O₁ = restrictedTransmissionOp k E l O₁ O₂ hsub := by
  obtain ⟨hS0_open, _⟩ := sectionAt_isOpen_and_finite hO₁ ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, _⟩ := sectionAt_isOpen_and_finite hO₁ ⟨hl.le, le_rfl⟩
  refine clm_ext_on_testFnPlane hS0_open fun f => ?_
  apply ext_inner_left ℝ
  intro y
  have hclm := clm_ext_on_testFnPlane hSl_open
    (A := InnerProductSpace.toDual ℝ _ (transmissionOp k E l O₁ (toL2Section f)))
    (B := InnerProductSpace.toDual ℝ _ (restrictedTransmissionOp k E l O₁ O₂ hsub (toL2Section f)))
    fun g => by
      simp only [InnerProductSpace.toDual_apply_apply]
      rw [real_inner_comm (toL2Section g) (transmissionOp k E l O₁ _),
        real_inner_comm (toL2Section g) (restrictedTransmissionOp k E l O₁ O₂ hsub _)]
      obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO₁.1 f
      obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO₁.1 g
      let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      let f₂ : TestFnPlane k (sectionAt O₂ 0) :=
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans (fun _ hy => hsub hy)⟩
      let g₂ : TestFnPlane k (sectionAt O₂ l) :=
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, g.tsupport_subset.trans (fun _ hy => hsub hy)⟩
      have hη₀₂ : IsEndLifting k l O₂ 0 f₂.toFun η₀ :=
        ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1.trans hsub, hη₀.2.2.2⟩
      have hηₗ₂ : IsEndLifting k l O₂ l g₂.toFun ηₗ :=
        ⟨hηₗ.1, hηₗ.2.1, hηₗ.2.2.1.trans hsub, hηₗ.2.2.2⟩
      have hu₀₂ : IsDirichletCorrection k E l O₂ η₀ (embedH10CLM hsub u₀) := by
        intro v
        let v₁ : SlabTestFn k (slabInterior l O₁) :=
          ⟨v.toFun, v.contDiff, v.hasCompactSupport, by rw [hG]; exact v.tsupport_subset⟩
        have hv_eq : embedTestFn hsub v₁ = v := by ext p; rfl
        rw [← hv_eq, ← embedH10CLM_toH10 hsub v₁, energyForm_embedH10CLM hsub]
        exact hu₀ v₁
      have huₗ₂ : IsDirichletCorrection k E l O₂ ηₗ (embedH10CLM hsub uₗ) := by
        intro v
        let v₁ : SlabTestFn k (slabInterior l O₁) :=
          ⟨v.toFun, v.contDiff, v.hasCompactSupport, by rw [hG]; exact v.tsupport_subset⟩
        have hv_eq : embedTestFn hsub v₁ = v := by ext p; rfl
        rw [← hv_eq, ← embedH10CLM_toH10 hsub v₁, energyForm_embedH10CLM hsub]
        exact huₗ v₁
      have h1 := transmissionOp_spec hk hl hE hO₁ f g η₀ ηₗ u₀ uₗ hη₀ hηₗ hu₀ huₗ
      have h2 := transmissionOp_spec hk hl hE hO₂ f₂ g₂ η₀ ηₗ (embedH10CLM hsub u₀) (embedH10CLM hsub uₗ)
        hη₀₂ hηₗ₂ hu₀₂ huₗ₂
      rw [energyForm_embedH10CLM hsub] at h2
      rw [h1, ← h2]
      simp only [restrictedTransmissionOp, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
  have hy := congrArg (fun φ : L2Section k (sectionAt O₁ l) →L[ℝ] ℝ => φ y) hclm
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hy

/-- Disjointly supported `H¹₀` functions are `energyForm`-orthogonal! -/
lemma energyForm_embedH10CLM_disjoint {k : ℕ} {E l : ℝ} {O₁ O₂ O : Set (SlabPoint k)}
    (h1 : O₁ ⊆ O) (h2 : O₂ ⊆ O) (hdisj : Disjoint O₁ O₂)
    (u₁ : H10Space k l O₁) (u₂ : H10Space k l O₂) :
    energyForm k E l O (embedH10CLM h1 u₁) (embedH10CLM h2 u₂) = 0 := by
  induction u₁, u₂ using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((energyForm k E l O).continuous₂.comp
        (((embedH10CLM h1).continuous.comp continuous_fst).prodMk
          ((embedH10CLM h2).continuous.comp continuous_snd)))
      continuous_const
  | ih a b =>
    change energyForm k E l O (embedH10CLM h1 (toH10 a)) (embedH10CLM h2 (toH10 b)) = 0
    rw [embedH10CLM_toH10, embedH10CLM_toH10, SobolevSlab.energyForm_toH10]
    unfold slabForm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
    have hdisj_ts : Disjoint (tsupport a.toFun) (tsupport b.toFun) :=
      hdisj.mono (a.tsupport_subset.trans Set.inter_subset_left)
        (b.tsupport_subset.trans Set.inter_subset_left)
    by_cases hp : p ∈ tsupport a.toFun
    · have hnb : p ∉ tsupport b.toFun := Set.disjoint_left.mp hdisj_ts hp
      have hev : b.toFun =ᶠ[𝓝 p] (fun _ : SlabPoint k => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnb] with q hq
        exact image_eq_zero_of_notMem_tsupport hq
      have hb0 : b.toFun p = 0 := image_eq_zero_of_notMem_tsupport hnb
      have hfd : fderiv ℝ b.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
      simp [embedTestFn, gradInner, pdT, pdY, hb0, hfd]
    · have hev : a.toFun =ᶠ[𝓝 p] (fun _ : SlabPoint k => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hp] with q hq
        exact image_eq_zero_of_notMem_tsupport hq
      have ha0 : a.toFun p = 0 := image_eq_zero_of_notMem_tsupport hp
      have hfd : fderiv ℝ a.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
      simp [embedTestFn, gradInner, pdT, pdY, ha0, hfd]

/-- If `O = ⋃ r : Fin N, O r` is a finite union of pairwise disjoint bounded open slabs,
then `transmissionOp k E l O` is the orthogonal direct sum of `transmissionOp k E l (O r)`. -/
lemma transmissionOp_disjointUnion {k N : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Fin N → Set (SlabPoint k)}
    (hO : ∀ r, IsBoundedOpenSlab k l (O r))
    (hdisj : Pairwise fun r s => Disjoint (O r) (O s)) :
    let U := ⋃ r : Fin N, O r
    have hsub : ∀ r, O r ⊆ U := fun r => Set.subset_iUnion O r
    transmissionOp k E l U =
      ∑ r : Fin N,
        (inclusionL2 (show sectionAt (O r) l ⊆ sectionAt U l from fun _ hy => hsub r hy)).comp
          ((transmissionOp k E l (O r)).comp
            (inclusionL2 (show sectionAt (O r) 0 ⊆ sectionAt U 0 from fun _ hy => hsub r hy)).adjoint) := by
  intro U hsub
  have hU_open : IsOpen U := isOpen_iUnion fun r => (hO r).1
  have hU_bdd : Bornology.IsBounded (U ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k)))) := by
    have heq : U ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) =
        ⋃ r : Fin N, (O r ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k)))) := by
      ext p; simp [U]
    rw [heq]
    exact Bornology.isBounded_iUnion.mpr fun r => (hO r).2
  have hU : IsBoundedOpenSlab k l U := ⟨hU_open, hU_bdd⟩
  let S : L2Section k (sectionAt U 0) →L[ℝ] L2Section k (sectionAt U l) :=
    ∑ r : Fin N,
      (inclusionL2 (show sectionAt (O r) l ⊆ sectionAt U l from fun _ hy => hsub r hy)).comp
        ((transmissionOp k E l (O r)).comp
          (inclusionL2 (show sectionAt (O r) 0 ⊆ sectionAt U 0 from fun _ hy => hsub r hy)).adjoint)
  have hsec_union : ∀ t : ℝ, sectionAt U t = ⋃ r : Fin N, sectionAt (O r) t := fun t => by
    ext y; simp [sectionAt, U]
  have hsec_open : ∀ (t : ℝ) (r : Fin N), IsOpen (sectionAt (O r) t) := fun t r =>
    (hO r).1.preimage (continuous_const.prodMk continuous_id)
  have hsec_disj : ∀ t : ℝ, Pairwise fun r s => Disjoint (sectionAt (O r) t) (sectionAt (O s) t) := by
    intro t r s hrs
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact Set.disjoint_left.mp (hdisj hrs) hy1 hy2
  have hG_union : slabInterior l U = ⋃ r : Fin N, slabInterior l (O r) := by
    ext p; simp [slabInterior, U]
  have hG_open : ∀ r : Fin N, IsOpen (slabInterior l (O r)) := fun r =>
    (hO r).1.inter (isOpen_Ioo.prod isOpen_univ)
  have hG_disj : Pairwise fun r s => Disjoint (slabInterior l (O r)) (slabInterior l (O s)) :=
    fun r s hrs => (hdisj hrs).mono Set.inter_subset_left Set.inter_subset_left
  obtain ⟨hS0_open, _⟩ := sectionAt_isOpen_and_finite hU ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, _⟩ := sectionAt_isOpen_and_finite hU ⟨hl.le, le_rfl⟩
  -- Helper: adjoint of `inclusionL2` on `toL2Section f` equals `toL2Section` of the `r`-th piece!
  have hadj_piece : ∀ (t : ℝ) (f : TestFnPlane k (sectionAt U t)) (r : Fin N),
      have hp := smooth_indicator_disjoint_open (hsec_open t) (hsec_disj t) f.contDiff
        f.hasCompactSupport (by rw [← hsec_union t]; exact f.tsupport_subset) r
      (inclusionL2 (show sectionAt (O r) t ⊆ sectionAt U t from fun _ hy => hsub r hy)).adjoint
        (toL2Section f) = toL2Section ⟨(sectionAt (O r) t).indicator f.toFun, hp.1, hp.2.1, hp.2.2⟩ := by
    intro t f r hp
    apply ext_inner_left ℝ
    intro h
    rw [ContinuousLinearMap.adjoint_inner_right, inner_L2Section_eq, inner_L2Section_eq]
    refine integral_congr_ae ?_
    filter_upwards [h.2, toL2Section_coeFn f,
      toL2Section_coeFn ⟨(sectionAt (O r) t).indicator f.toFun, hp.1, hp.2.1, hp.2.2⟩]
      with y hy0 hfy hfry
    change (h : Euc k → ℝ) y * ((toL2Section f : L2Section k (sectionAt U t)) : Euc k → ℝ) y = _
    rw [hfy, hfry]
    by_cases hy : y ∈ sectionAt (O r) t
    · simp [hy]
    · simp [hy, hy0 hy]
  -- Prove `transmissionOp k E l U = S` by testing on `TestFnPlane`
  refine clm_ext_on_testFnPlane hS0_open fun f => ?_
  apply ext_inner_left ℝ
  intro y
  have hclm := clm_ext_on_testFnPlane hSl_open
    (A := InnerProductSpace.toDual ℝ _ (transmissionOp k E l U (toL2Section f)))
    (B := InnerProductSpace.toDual ℝ _ (S (toL2Section f)))
    fun g => by
      simp only [InnerProductSpace.toDual_apply_apply]
      rw [real_inner_comm (toL2Section g) (transmissionOp k E l U _),
        real_inner_comm (toL2Section g) (S _)]
      -- Split `f` and `g` into pieces `f_r`, `g_r`
      let fr : ∀ r : Fin N, TestFnPlane k (sectionAt (O r) 0) := fun r =>
        let hp := smooth_indicator_disjoint_open (hsec_open 0) (hsec_disj 0) f.contDiff
          f.hasCompactSupport (by rw [← hsec_union 0]; exact f.tsupport_subset) r
        ⟨(sectionAt (O r) 0).indicator f.toFun, hp.1, hp.2.1, hp.2.2⟩
      let gr : ∀ r : Fin N, TestFnPlane k (sectionAt (O r) l) := fun r =>
        let hp := smooth_indicator_disjoint_open (hsec_open l) (hsec_disj l) g.contDiff
          g.hasCompactSupport (by rw [← hsec_union l]; exact g.tsupport_subset) r
        ⟨(sectionAt (O r) l).indicator g.toFun, hp.1, hp.2.1, hp.2.2⟩
      -- Compute RHS = ∑ r, ⟪toL2Section (gr r), T_{O r} (toL2Section (fr r))⟫
      have hRHS : ⟪toL2Section g, S (toL2Section f)⟫ =
          ∑ r : Fin N, ⟪toL2Section (gr r), transmissionOp k E l (O r) (toL2Section (fr r))⟫ := by
        have hsum_apply : S (toL2Section f) = ∑ r : Fin N,
            (inclusionL2 (show sectionAt (O r) l ⊆ sectionAt U l from fun _ hy => hsub r hy))
              (transmissionOp k E l (O r)
                ((inclusionL2 (show sectionAt (O r) 0 ⊆ sectionAt U 0 from fun _ hy => hsub r hy)).adjoint
                  (toL2Section f))) :=
          clm_finset_sum_apply Finset.univ _ (toL2Section f)
        rw [hsum_apply, inner_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj_piece 0 f r, hadj_piece l g r]
      -- Compute LHS via liftings and Dirichlet corrections
      choose η₀r hη₀r using fun r : Fin N =>
        SobolevTrace.exists_endLifting hl (Or.inl rfl) (hO r).1 (fr r)
      choose ηₗr hηₗr using fun r : Fin N =>
        SobolevTrace.exists_endLifting hl (Or.inr rfl) (hO r).1 (gr r)
      let u₀r : ∀ r : Fin N, H10Space k l (O r) := fun r =>
        SobolevTrace.dirichletCorrOf hl hE ⟨η₀r r, (hη₀r r).1, (hη₀r r).2.1, (hη₀r r).2.2.1⟩
      let uₗr : ∀ r : Fin N, H10Space k l (O r) := fun r =>
        SobolevTrace.dirichletCorrOf hl hE ⟨ηₗr r, (hηₗr r).1, (hηₗr r).2.1, (hηₗr r).2.2.1⟩
      have hu₀r : ∀ r : Fin N, IsDirichletCorrection k E l (O r) (η₀r r) (u₀r r) := fun r =>
        SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀r r, (hη₀r r).1, (hη₀r r).2.1, (hη₀r r).2.2.1⟩
      have huₗr : ∀ r : Fin N, IsDirichletCorrection k E l (O r) (ηₗr r) (uₗr r) := fun r =>
        SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗr r, (hηₗr r).1, (hηₗr r).2.1, (hηₗr r).2.2.1⟩
      let η₀ : SlabPoint k → ℝ := fun p => ∑ r : Fin N, η₀r r p
      let ηₗ : SlabPoint k → ℝ := fun p => ∑ r : Fin N, ηₗr r p
      let u₀ : H10Space k l U := ∑ r : Fin N, embedH10CLM (hsub r) (u₀r r)
      let uₗ : H10Space k l U := ∑ r : Fin N, embedH10CLM (hsub r) (uₗr r)
      have hcd_sum : ∀ (G : Fin N → SlabPoint k → ℝ), (∀ r, ContDiff ℝ (∞ : WithTop ℕ∞) (G r)) →
          ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => ∑ r : Fin N, G r p) := by
        intro G hG
        have h : ∀ s : Finset (Fin N), ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => ∑ r ∈ s, G r p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [contDiff_const]
          | @insert a s ha ih =>
            convert (hG a).add ih using 1; ext p; simp [Finset.sum_insert ha]
        exact h Finset.univ
      have hts_sum : ∀ (G : Fin N → SlabPoint k → ℝ),
          tsupport (fun p => ∑ r : Fin N, G r p) ⊆ ⋃ r : Fin N, tsupport (G r) := by
        intro G
        refine closure_minimal (fun p hp => ?_)
          (isClosed_iUnion_of_finite fun r => isClosed_tsupport (G r))
        by_contra hnot
        simp only [Set.mem_iUnion, not_exists] at hnot
        exact hp (Finset.sum_eq_zero fun r _ => image_eq_zero_of_notMem_tsupport (hnot r))
      have hcs_sum : ∀ (G : Fin N → SlabPoint k → ℝ), (∀ r, HasCompactSupport (G r)) →
          HasCompactSupport (fun p => ∑ r : Fin N, G r p) := fun G hG =>
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_iUnion fun r => hG r) (subset_closure.trans (hts_sum G))
      have hη₀ : IsEndLifting k l U 0 f.toFun η₀ := by
        refine ⟨hcd_sum η₀r fun r => (hη₀r r).1, hcs_sum η₀r fun r => (hη₀r r).2.1, ?_, ?_, ?_, ?_⟩
        · exact (hts_sum η₀r).trans (Set.iUnion_mono fun r => (hη₀r r).2.2.1)
        · intro z
          change ∑ r : Fin N, η₀r r (0, z) = f.toFun z
          simp_rw [(hη₀r _).2.2.2.1 z]
          exact sum_indicator_disjoint_open (hsec_disj 0)
            (by rw [← hsec_union 0]; exact f.tsupport_subset) z
        · intro z
          change ∑ r : Fin N, η₀r r (l - 0, z) = 0
          exact Finset.sum_eq_zero fun r _ => (hη₀r r).2.2.2.2.1 z
        · intro p hp
          obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hts_sum η₀r hp)
          exact (hη₀r r).2.2.2.2.2 p hr
      have hηₗ : IsEndLifting k l U l g.toFun ηₗ := by
        refine ⟨hcd_sum ηₗr fun r => (hηₗr r).1, hcs_sum ηₗr fun r => (hηₗr r).2.1, ?_, ?_, ?_, ?_⟩
        · exact (hts_sum ηₗr).trans (Set.iUnion_mono fun r => (hηₗr r).2.2.1)
        · intro z
          change ∑ r : Fin N, ηₗr r (l, z) = g.toFun z
          simp_rw [(hηₗr _).2.2.2.1 z]
          exact sum_indicator_disjoint_open (hsec_disj l)
            (by rw [← hsec_union l]; exact g.tsupport_subset) z
        · intro z
          change ∑ r : Fin N, ηₗr r (l - l, z) = 0
          exact Finset.sum_eq_zero fun r _ => (hηₗr r).2.2.2.2.1 z
        · intro p hp
          obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hts_sum ηₗr hp)
          exact (hηₗr r).2.2.2.2.2 p hr
      -- Helper: `IsDirichletCorrection` for sum `∑ r, embedH10CLM (hsub r) (ur r)`
      have hdir_sum : ∀ (ηr : Fin N → SlabPoint k → ℝ) (ur : ∀ r, H10Space k l (O r)),
          (∀ r, ContDiff ℝ (∞ : WithTop ℕ∞) (ηr r) ∧ HasCompactSupport (ηr r) ∧ tsupport (ηr r) ⊆ O r) →
          (∀ r, IsDirichletCorrection k E l (O r) (ηr r) (ur r)) →
          IsDirichletCorrection k E l U (fun p => ∑ r : Fin N, ηr r p)
            (∑ r : Fin N, embedH10CLM (hsub r) (ur r)) := by
        intro ηr ur hηr_prop hur v
        let vr : ∀ r : Fin N, SlabTestFn k (slabInterior l (O r)) := fun r =>
          let hp := smooth_indicator_disjoint_open hG_open hG_disj v.contDiff
            v.hasCompactSupport (by rw [← hG_union]; exact v.tsupport_subset) r
          ⟨(slabInterior l (O r)).indicator v.toFun, hp.1, hp.2.1, hp.2.2⟩
        have hv_eq : v = ∑ r : Fin N, embedTestFn (hsub r) (vr r) := by
          ext p
          have hval : ∀ s : Finset (Fin N), (∑ r ∈ s, embedTestFn (hsub r) (vr r)).toFun p =
              ∑ r ∈ s, (vr r).toFun p := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, slabTestFn_toFun_add, Pi.add_apply, ih]
              rfl
          rw [hval Finset.univ]
          exact (sum_indicator_disjoint_open hG_disj
            (by rw [← hG_union]; exact v.tsupport_subset) p).symm
        have htoH10_v : toH10 v = ∑ r : Fin N, embedH10CLM (hsub r) (toH10 (vr r)) := by
          rw [hv_eq]
          have hgen : ∀ s : Finset (Fin N),
              toH10 (∑ r ∈ s, embedTestFn (hsub r) (vr r)) =
              ∑ r ∈ s, embedH10CLM (hsub r) (toH10 (vr r)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => rfl
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change ((embedTestFn (hsub a) (vr a) + ∑ r ∈ s, embedTestFn (hsub r) (vr r) :
                SlabTestFn k (slabInterior l U)) : H10Space k l U) = _
              rw [UniformSpace.Completion.coe_add]
              change toH10 (embedTestFn (hsub a) (vr a)) + toH10 (∑ r ∈ s, embedTestFn (hsub r) (vr r)) = _
              rw [← embedH10CLM_toH10 (hsub a) (vr a), ih]
          exact hgen Finset.univ
        rw [htoH10_v, map_sum (energyForm k E l U), clm_finset_sum_apply]
        have hlhs_eq : ∑ r : Fin N, energyForm k E l U (embedH10CLM (hsub r) (toH10 (vr r)))
            (∑ s : Fin N, embedH10CLM (hsub s) (ur s)) =
            ∑ r : Fin N, -(slabForm E (vr r).toFun (ηr r)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_sum, Finset.sum_eq_single r]
          · rw [energyForm_embedH10CLM (hsub r), hur r (vr r)]
          · intro s _ hsr
            exact energyForm_embedH10CLM_disjoint (hsub r) (hsub s) (hdisj hsr.symm) _ _
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [hlhs_eq, Finset.sum_neg_distrib]
        congr 1
        -- Show `slabForm E v.toFun (∑ s, ηr s) = ∑ r, slabForm E (vr r).toFun (ηr r)`
        unfold slabForm
        have hpoint : ∀ p : SlabPoint k,
            gradInner v.toFun (fun q => ∑ s : Fin N, ηr s q) p - E * (v.toFun p * ∑ s : Fin N, ηr s p) =
            ∑ r : Fin N, (gradInner (vr r).toFun (ηr r) p - E * ((vr r).toFun p * ηr r p)) := by
          intro p
          by_cases hp : p ∈ ⋃ r : Fin N, slabInterior l (O r)
          · obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp hp
            have hv_loc : v.toFun =ᶠ[𝓝 p] (vr r₀).toFun := by
              filter_upwards [(hG_open r₀).mem_nhds hr₀] with q hq
              exact (Set.indicator_of_mem hq v.toFun).symm
            have hη_loc : (fun q => ∑ s : Fin N, ηr s q) =ᶠ[𝓝 p] ηr r₀ := by
              filter_upwards [(hO r₀).1.mem_nhds hr₀.1] with q hq
              rw [Finset.sum_eq_single r₀]
              · intro s _ hsr
                have hnot : q ∉ tsupport (ηr s) := fun hm =>
                  Set.disjoint_left.mp (hdisj hsr) ((hηr_prop s).2.2 hm) hq
                exact image_eq_zero_of_notMem_tsupport hnot
              · intro h; exact absurd (Finset.mem_univ r₀) h
            have hvr_zero : ∀ r : Fin N, r ≠ r₀ →
                (vr r).toFun p = 0 ∧ pdT (vr r).toFun p = 0 ∧ ∀ i, pdY i (vr r).toFun p = 0 := by
              intro r hrr₀
              have hnot : p ∉ tsupport (vr r).toFun := fun hm =>
                Set.disjoint_left.mp (hG_disj hrr₀) ((vr r).tsupport_subset hm) hr₀
              have hev : (vr r).toFun =ᶠ[𝓝 p] (fun _ : SlabPoint k => (0 : ℝ)) := by
                filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with q hq
                exact image_eq_zero_of_notMem_tsupport hq
              have hfd : fderiv ℝ (vr r).toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
              exact ⟨image_eq_zero_of_notMem_tsupport hnot, by simp [pdT, hfd], fun i => by simp [pdY, hfd]⟩
            symm
            rw [Finset.sum_eq_single r₀]
            · have hη_pt : (∑ s : Fin N, ηr s p) = ηr r₀ p := hη_loc.eq_of_nhds
              simp only [gradInner, pdT, pdY, hv_loc.fderiv_eq, hη_loc.fderiv_eq,
                hv_loc.eq_of_nhds, hη_pt]
            · intro r _ hrr₀
              obtain ⟨h1, h2, h3⟩ := hvr_zero r hrr₀
              simp [gradInner, h1, h2, h3]
            · intro h; exact absurd (Finset.mem_univ r₀) h
          · have hnotv : p ∉ tsupport v.toFun := fun hm => hp (hG_union ▸ v.tsupport_subset hm)
            have hevv : v.toFun =ᶠ[𝓝 p] (fun _ : SlabPoint k => (0 : ℝ)) := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnotv] with q hq
              exact image_eq_zero_of_notMem_tsupport hq
            have hfdv : fderiv ℝ v.toFun p = 0 := by rw [hevv.fderiv_eq, fderiv_const_apply]
            have hv0 : v.toFun p = 0 := image_eq_zero_of_notMem_tsupport hnotv
            have hvr0 : ∀ r : Fin N,
                gradInner (vr r).toFun (ηr r) p - E * ((vr r).toFun p * ηr r p) = 0 := by
              intro r
              have hnotr : p ∉ tsupport (vr r).toFun := fun hm =>
                hp (Set.mem_iUnion.mpr ⟨r, (vr r).tsupport_subset hm⟩)
              have hevr : (vr r).toFun =ᶠ[𝓝 p] (fun _ : SlabPoint k => (0 : ℝ)) := by
                filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnotr] with q hq
                exact image_eq_zero_of_notMem_tsupport hq
              have hfdr : fderiv ℝ (vr r).toFun p = 0 := by rw [hevr.fderiv_eq, fderiv_const_apply]
              simp [gradInner, pdT, pdY, hfdr, image_eq_zero_of_notMem_tsupport hnotr]
            rw [Finset.sum_eq_zero fun r _ => hvr0 r]
            simp [gradInner, pdT, pdY, hfdv, hv0]
        simp_rw [hpoint]
        have hint_r : ∀ r : Fin N, Integrable (fun p =>
            gradInner (vr r).toFun (ηr r) p - E * ((vr r).toFun p * ηr r p)) := by
          intro r
          have hvr1 := (vr r).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
          have hη1 := (hηr_prop r).1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
          have h1 : Integrable (fun p => pdT (vr r).toFun p * pdT (ηr r) p) :=
            (((hvr1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              ((HasCompactSupport.comp_left ((vr r).hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right)
          have h2 : Integrable (fun p => ∑ i : Fin k, pdY i (vr r).toFun p * pdY i (ηr r) p) := by
            have h : ∀ s : Finset (Fin k), Integrable (fun p => ∑ i ∈ s, pdY i (vr r).toFun p * pdY i (ηr r) p) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                have ht : Integrable (fun p => pdY a (vr r).toFun p * pdY a (ηr r) p) :=
                  (((hvr1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                    ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                    ((HasCompactSupport.comp_left ((vr r).hasCompactSupport.fderiv ℝ)
                      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single a 1)) rfl).mul_right)
                exact (ht.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert ha])
            exact h Finset.univ
          have h3 : Integrable (fun p => E * ((vr r).toFun p * ηr r p)) :=
            (((vr r).contDiff.continuous.mul (hηr_prop r).1.continuous).integrable_of_hasCompactSupport
              (vr r).hasCompactSupport.mul_right).const_mul E
          exact (h1.add h2).sub h3
        exact (integral_finset_sum_s Finset.univ fun r _ => hint_r r).symm
      have hu₀ : IsDirichletCorrection k E l U η₀ u₀ :=
        hdir_sum η₀r u₀r (fun r => ⟨(hη₀r r).1, (hη₀r r).2.1, (hη₀r r).2.2.1⟩) hu₀r
      have huₗ : IsDirichletCorrection k E l U ηₗ uₗ :=
        hdir_sum ηₗr uₗr (fun r => ⟨(hηₗr r).1, (hηₗr r).2.1, (hηₗr r).2.2.1⟩) huₗr
      have hLHS := transmissionOp_spec hk hl hE hU f g η₀ ηₗ u₀ uₗ hη₀ hηₗ hu₀ huₗ
      rw [hLHS, hRHS]
      dsimp only [u₀, uₗ]
      rw [map_sum (energyForm k E l U), clm_finset_sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum, Finset.sum_eq_single r]
      · rw [energyForm_embedH10CLM (hsub r)]
        exact (transmissionOp_spec hk hl hE (hO r) (fr r) (gr r) (η₀r r) (ηₗr r)
          (u₀r r) (uₗr r) (hη₀r r) (hηₗr r) (hu₀r r) (huₗr r)).symm
      · intro s _ hsr
        exact energyForm_embedH10CLM_disjoint (hsub r) (hsub s) (hdisj hsr.symm) _ _
      · intro hr; exact absurd (Finset.mem_univ r) hr
  have hy := congrArg (fun φ : L2Section k (sectionAt U l) →L[ℝ] ℝ => φ y) hclm
  change ⟪y, transmissionOp k E l U (toL2Section f)⟫ = ⟪y, S (toL2Section f)⟫
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm (y)] using hy

/-! ## Section 5: Part 2 — Failure of the end-area bound for `0 < q < 1` -/

/-- General box kernel `K_{a, b}(y, y') = ∑' j, g_l(r_j) φ_j(y) φ_j(y')`. -/
def genBoxKernel {k : ℕ} (E l : ℝ) (a b : Fin k → ℝ) (y y' : Euc k) : ℝ :=
  ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y'

lemma genBoxKernel_unit_pos_on_nbhd {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    let a₀ : Fin k → ℝ := fun _ => 0
    let b₀ : Fin k → ℝ := fun _ => 1
    ∃ c₀ > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ y y' : Euc k,
        (∀ i : Fin k, |y i - 1 / 2| < δ) →
        (∀ i : Fin k, |y' i - 1 / 2| < δ) →
        c₀ ≤ genBoxKernel E l a₀ b₀ y y' := by
  intro a₀ b₀
  have hab₀ : ∀ i : Fin k, a₀ i < b₀ i := fun _ => zero_lt_one
  have hsum_g : Summable (fun j : Fin k → ℕ => gFunc E l (boxFreq a₀ b₀ j)) := by
    simpa using summable_gFunc_boxFreq_rpow hl hE one_pos hab₀
  have hM_sin : ∀ j (z : Euc k), |boxSine a₀ b₀ j z| ≤ (Real.sqrt 2) ^ k := fun j z => by
    have h := abs_boxSine_le a₀ b₀ j z
    simpa [a₀, b₀] using h
  have hterm_bd : ∀ j (p : Euc k × Euc k),
      ‖gFunc E l (boxFreq a₀ b₀ j) * boxSine a₀ b₀ j p.1 * boxSine a₀ b₀ j p.2‖ ≤
        (2 : ℝ) ^ k * gFunc E l (boxFreq a₀ b₀ j) := by
    intro j p
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul,
      abs_of_pos (gFunc_pos hl hE (boxFreq_nonneg a₀ b₀ j))]
    have h1 : |boxSine a₀ b₀ j p.1| * |boxSine a₀ b₀ j p.2| ≤ (2 : ℝ) ^ k := by
      calc |boxSine a₀ b₀ j p.1| * |boxSine a₀ b₀ j p.2|
          ≤ (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k :=
            mul_le_mul (hM_sin j p.1) (hM_sin j p.2) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt 2 * Real.sqrt 2) ^ k := (mul_pow _ _ k).symm
        _ = (2 : ℝ) ^ k := by rw [Real.mul_self_sqrt (by norm_num)]
    calc gFunc E l (boxFreq a₀ b₀ j) * (|boxSine a₀ b₀ j p.1| * |boxSine a₀ b₀ j p.2|)
        ≤ gFunc E l (boxFreq a₀ b₀ j) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left h1 (gFunc_pos hl hE (boxFreq_nonneg a₀ b₀ j)).le
      _ = (2 : ℝ) ^ k * gFunc E l (boxFreq a₀ b₀ j) := mul_comm _ _
  have hK_cont : Continuous (fun p : Euc k × Euc k => genBoxKernel E l a₀ b₀ p.1 p.2) :=
    continuous_tsum
      (fun j => (continuous_const.mul ((contDiff_boxSine a₀ b₀ j).continuous.comp continuous_fst)).mul
        ((contDiff_boxSine a₀ b₀ j).continuous.comp continuous_snd))
      (hsum_g.mul_left ((2 : ℝ) ^ k)) hterm_bd
  -- Strictly positive at the center `y_* = (1/2, ..., 1/2)`
  let yStar : Euc k := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hsum_yStar : Summable (fun j : Fin k → ℕ =>
      gFunc E l (boxFreq a₀ b₀ j) * boxSine a₀ b₀ j yStar * boxSine a₀ b₀ j yStar) :=
    Summable.of_norm_bounded (hsum_g.mul_left ((2 : ℝ) ^ k)) (fun j => hterm_bd j (yStar, yStar))
  have hnn_yStar : ∀ j : Fin k → ℕ,
      0 ≤ gFunc E l (boxFreq a₀ b₀ j) * boxSine a₀ b₀ j yStar * boxSine a₀ b₀ j yStar := fun j => by
    rw [mul_assoc]; exact mul_nonneg (gFunc_pos hl hE (boxFreq_nonneg a₀ b₀ j)).le (mul_self_nonneg _)
  have h0_pos : 0 < gFunc E l (boxFreq a₀ b₀ (fun _ => 0)) *
      boxSine a₀ b₀ (fun _ => 0) yStar * boxSine a₀ b₀ (fun _ => 0) yStar := by
    have hval : boxSine a₀ b₀ (fun _ => 0) yStar = (Real.sqrt 2) ^ k := by
      rw [boxSine_eq_prod_sine1d]
      have hfac : ∀ i : Fin k, sine1d (a₀ i) (b₀ i) 0 (yStar i) = Real.sqrt 2 := fun i => by
        simp only [sine1d, a₀, b₀, yStar, sub_zero, div_one, zero_add, Nat.cast_one,
          mul_one]
        have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
        change Real.sqrt 2 * Real.sin (Real.pi * (1 / 2 : ℝ)) = Real.sqrt 2
        rw [harg, Real.sin_pi_div_two, mul_one]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hval]
    exact mul_pos (mul_pos (gFunc_pos hl hE (boxFreq_nonneg a₀ b₀ _)) (by positivity)) (by positivity)
  have hK_pos : 0 < genBoxKernel E l a₀ b₀ yStar yStar :=
    lt_of_lt_of_le h0_pos (hsum_yStar.le_tsum (fun _ => 0) fun j _ => hnn_yStar j)
  set c₀ : ℝ := genBoxKernel E l a₀ b₀ yStar yStar / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hopen : IsOpen {p : Euc k × Euc k | c₀ < genBoxKernel E l a₀ b₀ p.1 p.2} :=
    isOpen_lt continuous_const hK_cont
  have hmem : (yStar, yStar) ∈ {p : Euc k × Euc k | c₀ < genBoxKernel E l a₀ b₀ p.1 p.2} := by
    show c₀ < genBoxKernel E l a₀ b₀ yStar yStar; dsimp [c₀]; linarith
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen (yStar, yStar) hmem
  set δ : ℝ := min (r / (Real.sqrt (k : ℝ) + 1)) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨c₀, hc₀_pos, δ, ⟨hδ_pos, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    fun y y' hy hy' => ?_⟩
  have hdist_le : ∀ z : Euc k, (∀ i : Fin k, |z i - 1 / 2| < δ) → dist z yStar < r := by
    intro z hz
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin k, ‖(z - yStar) i‖ ^ 2 ≤ (k : ℝ) * δ ^ 2 := by
      calc ∑ i : Fin k, ‖(z - yStar) i‖ ^ 2
          ≤ ∑ _i : Fin k, δ ^ 2 := Finset.sum_le_sum fun i _ => by
            have h1 : |(z - yStar) i| < δ := by simpa [yStar] using hz i
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
        _ = (k : ℝ) * δ ^ 2 := by simp
    have hrt : Real.sqrt (∑ i : Fin k, ‖(z - yStar) i‖ ^ 2) ≤ Real.sqrt (k : ℝ) * δ := by
      calc Real.sqrt (∑ i : Fin k, ‖(z - yStar) i‖ ^ 2)
          ≤ Real.sqrt ((k : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (k : ℝ) * δ := by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hδ_pos.le]
    have hδ_r : δ ≤ r / (Real.sqrt (k : ℝ) + 1) := min_le_left _ _
    have hlt1 : Real.sqrt (k : ℝ) * δ < (Real.sqrt (k : ℝ) + 1) * δ := by linarith
    have hle2 : (Real.sqrt (k : ℝ) + 1) * δ ≤ r := by
      have := mul_le_mul_of_nonneg_left hδ_r (by positivity : 0 ≤ Real.sqrt (k : ℝ) + 1)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hp_mem : (y, y') ∈ Metric.ball (yStar, yStar) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (hdist_le y hy) (hdist_le y' hy')
  exact (hball hp_mem).le

/-- Pairing of the indicator of a measurable subset `W ⊆ openBox a b` under `transmissionOp`
of `boxSlab l a b` equals the double integral of `genBoxKernel`. -/
lemma box_transmissionOp_indicator_inner {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {W : Set (Euc k)} (hW_meas : MeasurableSet W) (hW_sub : W ⊆ openBox a b) :
    have hW_fin : volume W < ⊤ := lt_of_le_of_lt (measure_mono hW_sub) (by
      rw [volume_openBox hab]; exact ENNReal.ofReal_lt_top)
    let u0 : L2Section k (sectionAt (boxSlab l a b) 0) :=
      ⟨(memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne)).toLp _, by
        show ∀ᵐ y ∂volume, y ∉ sectionAt (boxSlab l a b) 0 → _
        filter_upwards [MemLp.coeFn_toLp (memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne))]
          with y hy hnot
        rw [hy]; exact Set.indicator_of_notMem (fun hm => hnot (by rw [sectionAt_boxSlab_zero hl]; exact hW_sub hm)) _⟩
    let ul : L2Section k (sectionAt (boxSlab l a b) l) :=
      ⟨(memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne)).toLp _, by
        show ∀ᵐ y ∂volume, y ∉ sectionAt (boxSlab l a b) l → _
        filter_upwards [MemLp.coeFn_toLp (memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne))]
          with y hy hnot
        rw [hy]; exact Set.indicator_of_notMem (fun hm => hnot (by rw [sectionAt_boxSlab_top hl]; exact hW_sub hm)) _⟩
    ⟪ul, transmissionOp k E l (boxSlab l a b) u0⟫ =
      ∫ p in W ×ˢ W, genBoxKernel E l a b p.1 p.2 := by
  intro hW_fin u0 ul
  obtain ⟨_, _, hhas⟩ := box_transmissionOp_hasSum hk hl hE hab
  have hs := (hhas u0).map (innerSL ℝ ul) (innerSL ℝ ul).continuous
  change (innerSL ℝ ul) (transmissionOp k E l (boxSlab l a b) u0) = _
  rw [← hs.tsum_eq]
  have hcoeff0 : ∀ j : Fin k → ℕ,
      ⟪l2SectionCast (sectionAt_boxSlab_zero hl a b).symm (boxSineL2 hab j), u0⟫ =
        ∫ y in W, boxSine a b j y := fun j => by
    rw [inner_L2Section_eq, ← integral_indicator hW_meas]
    refine integral_congr_ae ?_
    filter_upwards [boxSineL2_coeFn hab j,
      MemLp.coeFn_toLp (memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne))]
      with y hbj hu
    change ((boxSineL2 hab j : L2Section k (openBox a b)) : Euc k → ℝ) y *
      ((memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne)).toLp _ : Euc k → ℝ) y = _
    rw [hbj, hu]
    by_cases hy : y ∈ W
    · simp [hy, hW_sub hy]
    · simp [hy]
  have hcoeffl : ∀ j : Fin k → ℕ,
      ⟪ul, l2SectionCast (sectionAt_boxSlab_top hl a b).symm (boxSineL2 hab j)⟫ =
        ∫ y in W, boxSine a b j y := fun j => by
    rw [real_inner_comm, inner_L2Section_eq, ← integral_indicator hW_meas]
    refine integral_congr_ae ?_
    filter_upwards [boxSineL2_coeFn hab j,
      MemLp.coeFn_toLp (memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne))]
      with y hbj hu
    change ((boxSineL2 hab j : L2Section k (openBox a b)) : Euc k → ℝ) y *
      ((memLp_indicator_const 2 hW_meas.nullMeasurableSet (1 : ℝ) (Or.inr hW_fin.ne)).toLp _ : Euc k → ℝ) y = _
    rw [hbj, hu]
    by_cases hy : y ∈ W
    · simp [hy, hW_sub hy]
    · simp [hy]
  have hterm_eq : ∀ j : Fin k → ℕ,
      (innerSL ℝ ul) ((gFunc E l (boxFreq a b j) *
          ⟪l2SectionCast (sectionAt_boxSlab_zero hl a b).symm (boxSineL2 hab j), u0⟫) •
        l2SectionCast (sectionAt_boxSlab_top hl a b).symm (boxSineL2 hab j)) =
      ∫ p in W ×ˢ W, gFunc E l (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2 := by
    intro j
    simp only [innerSL_apply_apply, hcoeff0 j]
    rw [inner_L2Section_smul_right, hcoeffl j, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmul := integral_prod_mul (μ := volume.restrict W) (ν := volume.restrict W)
      (f := fun y : Euc k => gFunc E l (boxFreq a b j) * boxSine a b j y)
      (g := fun y' : Euc k => boxSine a b j y')
    rw [integral_const_mul] at hmul
    rw [← hmul]
  simp_rw [Function.comp_apply, hterm_eq]
  -- Swap `∑' j` and `∫ p in W ×ˢ W`
  unfold genBoxKernel
  symm
  refine MeasureTheory.integral_tsum ?_ ?_
  · intro j
    exact ((continuous_const.mul ((contDiff_boxSine a b j).continuous.comp continuous_fst)).mul
      ((contDiff_boxSine a b j).continuous.comp continuous_snd)).aestronglyMeasurable
  · set M_s := (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) ^ 2
    have hMs_nn : 0 ≤ M_s := sq_nonneg _
    have hsum_g : Summable (fun j : Fin k → ℕ => gFunc E l (boxFreq a b j)) := by
      simpa using summable_gFunc_boxFreq_rpow hl hE one_pos hab
    have hWW_fin : volume (W ×ˢ W) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hW_fin hW_fin
    have hle : ∑' j : Fin k → ℕ, ∫⁻ p in W ×ˢ W,
          ‖gFunc E l (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2‖ₑ ≤
        (∑' j : Fin k → ℕ, ENNReal.ofReal (M_s * gFunc E l (boxFreq a b j))) * volume (W ×ˢ W) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun j => ?_
      calc ∫⁻ p in W ×ˢ W, ‖gFunc E l (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2‖ₑ
          ≤ ∫⁻ _p in W ×ˢ W, ENNReal.ofReal (M_s * gFunc E l (boxFreq a b j)) := by
            refine setLIntegral_mono' (hW_meas.prod hW_meas) fun p _ => ?_
            rw [Real.eNorm_eq_ofReal_abs, mul_assoc, abs_mul, abs_mul,
              abs_of_pos (gFunc_pos hl hE (boxFreq_nonneg a b j))]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : |boxSine a b j p.1| * |boxSine a b j p.2| ≤ M_s := by
              dsimp only [M_s]; rw [sq]
              exact mul_le_mul (abs_boxSine_le a b j p.1) (abs_boxSine_le a b j p.2)
                (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
            nlinarith [gFunc_pos hl hE (boxFreq_nonneg a b j)]
        _ = ENNReal.ofReal (M_s * gFunc E l (boxFreq a b j)) * volume (W ×ˢ W) :=
            MeasureTheory.setLIntegral_const _ _
    refine (lt_of_le_of_lt hle ?_).ne
    refine ENNReal.mul_lt_top ?_ hWW_fin
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hMs_nn (gFunc_pos hl hE (boxFreq_nonneg a b j)).le)
      (hsum_g.mul_left M_s)]
    exact ENNReal.ofReal_lt_top

/-- Two boxes with identical side lengths have identical singular values. -/
private lemma box_singularValue_eq_of_eq_widths {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a₁ b₁ a₂ b₂ : Fin k → ℝ}
    (hab₁ : ∀ i, a₁ i < b₁ i) (hab₂ : ∀ i, a₂ i < b₂ i)
    (hwidth : ∀ i, b₁ i - a₁ i = b₂ i - a₂ i) (n : ℕ) :
    singularValue (transmissionOp k E l (boxSlab l a₁ b₁)) n =
      singularValue (transmissionOp k E l (boxSlab l a₂ b₂)) n := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hfreq_eq : ∀ j : Fin k → ℕ, boxFreq a₁ b₁ j = boxFreq a₂ b₂ j := fun j => by
    unfold boxFreq; congr 1; refine Finset.sum_congr rfl fun i _ => by rw [hwidth i]
  obtain ⟨he0₁, hel₁, hhas₁⟩ := box_transmissionOp_hasSum hk hl hE hab₁
  obtain ⟨he0₂, hel₂, hhas₂⟩ := box_transmissionOp_hasSum hk hl hE hab₂
  have hsum1 : Summable (fun j : Fin k → ℕ => gFunc E l (boxFreq a₂ b₂ j)) := by
    simpa using summable_gFunc_boxFreq_rpow hl hE one_pos hab₂
  let e0₁ : (Fin k → ℕ) → L2Section k (sectionAt (boxSlab l a₁ b₁) 0) :=
    fun j => l2SectionCast (sectionAt_boxSlab_zero hl a₁ b₁).symm (boxSineL2 hab₁ j)
  let el₁ : (Fin k → ℕ) → L2Section k (sectionAt (boxSlab l a₁ b₁) l) :=
    fun j => l2SectionCast (sectionAt_boxSlab_top hl a₁ b₁).symm (boxSineL2 hab₁ j)
  have hhas₁' : ∀ x, HasSum (fun j : Fin k → ℕ =>
      (gFunc E l (boxFreq a₂ b₂ j) * ⟪e0₁ j, x⟫) • el₁ j) (transmissionOp k E l (boxSlab l a₁ b₁) x) := by
    intro x; simpa only [hfreq_eq] using hhas₁ x
  obtain ⟨φ₁, hsing₁, _⟩ := singularValue_diagonal_op (transmissionOp k E l (boxSlab l a₁ b₁))
    e0₁ he0₁ el₁ hel₁ (fun j => gFunc E l (boxFreq a₂ b₂ j))
    (fun j => gFunc_pos hl hE (boxFreq_nonneg a₂ b₂ j)) hsum1 hhas₁'
  obtain ⟨φ₂, hsing₂, _⟩ := singularValue_diagonal_op (transmissionOp k E l (boxSlab l a₂ b₂))
    _ he0₂ _ hel₂ (fun j => gFunc E l (boxFreq a₂ b₂ j))
    (fun j => gFunc_pos hl hE (boxFreq_nonneg a₂ b₂ j)) hsum1 hhas₂
  rw [hsing₁ n, hsing₂ n]
  have hanti₁ : Antitone (fun m => gFunc E l (boxFreq a₂ b₂ (φ₁ m))) := fun i j hij => by
    dsimp only; rw [← hsing₁ i, ← hsing₁ j]; exact singularValue_antitone _ hij
  have hanti₂ : Antitone (fun m => gFunc E l (boxFreq a₂ b₂ (φ₂ m))) := fun i j hij => by
    dsimp only; rw [← hsing₂ i, ← hsing₂ j]; exact singularValue_antitone _ hij
  have hle_both : ∀ (ψ₁ ψ₂ : ℕ ≃ (Fin k → ℕ)),
      Antitone (fun m => gFunc E l (boxFreq a₂ b₂ (ψ₁ m))) →
      Antitone (fun m => gFunc E l (boxFreq a₂ b₂ (ψ₂ m))) →
      gFunc E l (boxFreq a₂ b₂ (ψ₁ n)) ≤ gFunc E l (boxFreq a₂ b₂ (ψ₂ n)) := by
    intro ψ₁ ψ₂ h1' h2'
    by_contra hlt
    push Not at hlt
    have hmaps : ∀ j ∈ Finset.range (n + 1), ψ₂.symm (ψ₁ j) ∈ Finset.range n := by
      intro j hj
      rw [Finset.mem_range] at hj ⊢
      by_contra hge; push Not at hge
      have ha := h1' (Nat.lt_succ_iff.mp hj)
      have hb := h2' hge
      simp only [Equiv.apply_symm_apply] at hb
      linarith
    have hcard := Finset.card_le_card_of_injOn (fun j => ψ₂.symm (ψ₁ j)) hmaps
      (fun a _ b _ h => ψ₁.injective (ψ₂.symm.injective h))
    rw [Finset.card_range, Finset.card_range] at hcard
    omega
  exact le_antisymm (hle_both φ₁ φ₂ hanti₁ hanti₂) (hle_both φ₂ φ₁ hanti₂ hanti₁)

/-- `genBoxKernel` is integrable on any finite-measure subset of `ℝ^k × ℝ^k`. -/
private lemma genBoxKernel_integrableOn {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {S : Set (Euc k × Euc k)} (hS_fin : volume S < ⊤) :
    IntegrableOn (fun p : Euc k × Euc k => genBoxKernel E l a b p.1 p.2) S := by
  have hsum_g : Summable (fun j : Fin k → ℕ => gFunc E l (boxFreq a b j)) := by
    simpa using summable_gFunc_boxFreq_rpow hl hE one_pos hab
  set M_s := (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) ^ 2
  have hbd : ∀ j (p : Euc k × Euc k),
      ‖gFunc E l (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2‖ ≤
        M_s * gFunc E l (boxFreq a b j) := fun j p => by
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul,
      abs_of_pos (gFunc_pos hl hE (boxFreq_nonneg a b j))]
    have h1 : |boxSine a b j p.1| * |boxSine a b j p.2| ≤ M_s := by
      dsimp only [M_s]; rw [sq]
      exact mul_le_mul (abs_boxSine_le a b j p.1) (abs_boxSine_le a b j p.2)
        (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    nlinarith [gFunc_pos hl hE (boxFreq_nonneg a b j)]
  have hK_cont : Continuous (fun p : Euc k × Euc k => genBoxKernel E l a b p.1 p.2) :=
    continuous_tsum
      (fun j => (continuous_const.mul ((contDiff_boxSine a b j).continuous.comp continuous_fst)).mul
        ((contDiff_boxSine a b j).continuous.comp continuous_snd))
      (hsum_g.mul_left M_s) hbd
  refine (integrableOn_const (C := ∑' j, M_s * gFunc E l (boxFreq a b j)) hS_fin.ne).mono'
    hK_cont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have hsn : Summable (fun j : Fin k → ℕ =>
      ‖gFunc E l (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbd j p) (hsum_g.mul_left M_s)
  calc ‖genBoxKernel E l a b p.1 p.2‖
      ≤ ∑' j, ‖gFunc E l (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j, M_s * gFunc E l (boxFreq a b j) :=
        Summable.tsum_le_tsum (fun j => hbd j p) hsn (hsum_g.mul_left M_s)

/-- Helper: if `f : ℕ → ℝ` is nonnegative and summable, then `m ↦ f (m / N)` is summable
for any `N ≥ 1`. -/
private lemma summable_comp_div {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f)
    {N : ℕ} (hN : 0 < N) : Summable (fun m : ℕ => f (m / N)) := by
  let e : ℕ ≃ ℕ × Fin N :=
    { toFun := fun m => (m / N, ⟨m % N, Nat.mod_lt m hN⟩)
      invFun := fun p => N * p.1 + p.2.1
      left_inv := fun m => Nat.div_add_mod m N
      right_inv := fun ⟨q, ⟨r, hr⟩⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] }
  rw [← e.symm.summable_iff (f := fun m => f (m / N))]
  have hcomp : ((fun m : ℕ => f (m / N)) ∘ e.symm) = fun p : ℕ × Fin N => f p.1 := by
    ext ⟨q, ⟨r, hr⟩⟩
    change f ((N * q + r) / N) = f q
    rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]
  rw [hcomp]
  have hprod : Summable (fun p : ℕ × Fin N => f p.1 * (1 : ℝ)) :=
    Summable.mul_of_nonneg hf (Summable.of_finite (f := fun _ : Fin N => (1 : ℝ)))
      hf_nn (fun _ => zero_le_one)
  simpa using hprod

lemma smallPower_part2 {k : ℕ} (hk : 1 ≤ k) {l E q C : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ O : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧
      sectionArea O 0 = 1 ∧ sectionArea O l = 1 ∧
      C * Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst k E l q <
        schattenSum (transmissionOp k E l O) q := by
  obtain ⟨c₀, hc₀_pos, δ, hδ, hK_lb⟩ := genBoxKernel_unit_pos_on_nbhd (k := k) hl hE
  -- Choose `N ≥ 1` large enough that `(1/2) * N^(-1/k) < δ` and `C * freeSchattenConst < c₀^q * N^(1-q)`
  have hlim_r : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 / (k : ℝ))))) atTop (𝓝 0) := by
    have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have h1 := (tendsto_rpow_neg_atTop hk_pos).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h1.const_mul (1 / 2 : ℝ)
  have hlim_pow : Tendsto (fun N : ℕ => c₀ ^ q * ((N : ℝ) ^ (1 - q))) atTop atTop := by
    have h1 := (tendsto_rpow_atTop (by linarith : 0 < 1 - q)).comp tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hc₀_pos q) h1
  have hev1 : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 / (k : ℝ)))) < δ :=
    (tendsto_order.mp hlim_r).2 δ hδ.1
  have hev2 : ∀ᶠ N : ℕ in atTop,
      C * freeSchattenConst k E l q < c₀ ^ q * ((N : ℝ) ^ (1 - q)) :=
    (tendsto_atTop.mp hlim_pow) (C * freeSchattenConst k E l q + 1) |>.mono fun N hN => by linarith
  obtain ⟨N, ⟨hN_r, hN_gt⟩, hN_pos⟩ := ((hev1.and hev2).and (eventually_ge_atTop 1)).exists
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set rN : ℝ := (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 / (k : ℝ))))
  have hrN_pos : 0 < rN := by positivity
  have hrN_lt_δ : rN < δ := hN_r
  have hrN_lt_quarter : rN < 1 / 4 := hrN_lt_δ.trans hδ.2
  have h2rN_pow : (2 * rN) ^ k = 1 / (N : ℝ) := by
    have h2r : 2 * rN = (N : ℝ) ^ (-(1 / (k : ℝ))) := by dsimp [rN]; ring
    rw [h2r, ← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hexp : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp [hk_ne]
    rw [hexp, Real.rpow_neg_one, one_div]
  -- Define the `N` shifted chambers `O_r` (`r : Fin N`)
  let a : Fin N → Fin k → ℝ := fun r i => if i.1 = 0 then 2 * (r.1 : ℝ) else 0
  let b : Fin N → Fin k → ℝ := fun r i => if i.1 = 0 then 2 * (r.1 : ℝ) + 1 else 1
  have hab : ∀ r i, a r i < b r i := fun r i => by dsimp [a, b]; split_ifs <;> linarith
  let Q : Fin N → Set (Euc k) := fun r => openBox (a r) (b r)
  let wA : Fin N → Fin k → ℝ := fun r i => a r i + (1 / 2 - rN)
  let wB : Fin N → Fin k → ℝ := fun r i => a r i + (1 / 2 + rN)
  have hwAB : ∀ r i, wA r i < wB r i := fun r i => by dsimp [wA, wB]; linarith
  let W : Fin N → Set (Euc k) := fun r => openBox (wA r) (wB r)
  have hW_sub_Q : ∀ r, W r ⊆ Q r := by
    intro r y hy i
    have hi := hy i
    dsimp [wA, wB, a, b] at hi ⊢
    split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1, hi.2]
  let Or_set : Fin N → Set (SlabPoint k) := fun r =>
    (Set.Ioo 0 l ×ˢ Q r) ∪ (Set.Ioo (-1) (l + 1) ×ˢ W r)
  let O : Set (SlabPoint k) := ⋃ r : Fin N, Or_set r
  -- Basic geometry of `Or_set` and `O`
  have hOr_sub_box : ∀ r, Or_set r ⊆ boxSlab l (a r) (b r) := by
    intro r p hp
    rcases hp with ⟨ht, hq⟩ | ⟨ht, hw⟩
    · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hq⟩
    · exact ⟨ht, hW_sub_Q r hw⟩
  have hOr_open : ∀ r, IsOpen (Or_set r) := fun r =>
    (isOpen_Ioo.prod (isOpen_openBox _ _)).union (isOpen_Ioo.prod (isOpen_openBox _ _))
  have hOr_slab : ∀ r, IsBoundedOpenSlab k l (Or_set r) := fun r =>
    ⟨hOr_open r, (isBoundedOpenSlab_boxSlab hl (hab r)).2.subset
      (Set.inter_subset_inter_left _ (hOr_sub_box r))⟩
  have hOr_G : ∀ r, slabInterior l (Or_set r) = slabInterior l (boxSlab l (a r) (b r)) := by
    intro r
    rw [slabInterior_boxSlab hl (a r) (b r)]
    ext ⟨t, y⟩
    simp only [slabInterior, Or_set, Set.mem_inter_iff, Set.mem_union, Set.mem_prod,
      Set.mem_Ioo, Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, hq⟩ | ⟨_, hw⟩, ht⟩
      · exact ⟨ht, hq⟩
      · exact ⟨ht, hW_sub_Q r hw⟩
    · rintro ⟨ht, hq⟩
      exact ⟨Or.inl ⟨ht, hq⟩, ht⟩
  have hQ_disj : Pairwise fun r s : Fin N => Disjoint (Q r) (Q s) := by
    intro r s hrs
    rw [Set.disjoint_left]
    intro y hyr hys
    let i0 : Fin k := ⟨0, by omega⟩
    have h1 := hyr i0
    have h2 := hys i0
    simp only [a, b, i0, ite_true] at h1 h2
    have hne : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (s.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hgt
      linarith
  have hOr_disj : Pairwise fun r s : Fin N => Disjoint (Or_set r) (Or_set s) := fun r s hrs => by
    change Disjoint (Or_set r) (Or_set s)
    rw [Set.disjoint_left]
    intro p hpr hps
    exact Set.disjoint_left.mp (hQ_disj hrs) (hOr_sub_box r hpr).2 (hOr_sub_box s hps).2
  have hW_disj : Pairwise fun r s : Fin N => Disjoint (W r) (W s) :=
    fun r s hrs => (hQ_disj hrs).mono (hW_sub_Q r) (hW_sub_Q s)
  have hO_slab : IsBoundedOpenSlab k l O := by
    refine ⟨isOpen_iUnion hOr_open, ?_⟩
    have heq : O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) =
        ⋃ r : Fin N, (Or_set r ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k)))) := by
      ext p; simp [O]
    rw [heq]
    exact Bornology.isBounded_iUnion.mpr fun r => (hOr_slab r).2
  -- Sections at `0` and `l`
  have hsec_Or_0 : ∀ r, sectionAt (Or_set r) 0 = W r := fun r => by
    ext y; simp [sectionAt, Or_set, show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < l + 1 by linarith]
  have hsec_Or_l : ∀ r, sectionAt (Or_set r) l = W r := fun r => by
    ext y; simp [sectionAt, Or_set, show (-1 : ℝ) < l by linarith, show l < l + 1 by linarith]
  have hsec_O_0 : sectionAt O 0 = ⋃ r : Fin N, W r := by
    ext y; simp [sectionAt, O, ← hsec_Or_0]
  have hsec_O_l : sectionAt O l = ⋃ r : Fin N, W r := by
    ext y; simp [sectionAt, O, ← hsec_Or_l]
  have hvol_W : ∀ r : Fin N, volume (W r) = ENNReal.ofReal (1 / (N : ℝ)) := fun r => by
    rw [volume_openBox (hwAB r)]
    have hdiff : ∀ i : Fin k, wB r i - wA r i = 2 * rN := fun i => by dsimp [wA, wB]; ring
    simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2rN_pow]
  have hvol_unionW : volume (⋃ r : Fin N, W r) = 1 := by
    rw [measure_iUnion hW_disj fun r => measurableSet_openBox (wA r) (wB r)]
    simp_rw [hvol_W, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      mul_one_div_cancel hNR_pos.ne', ENNReal.ofReal_one]
  have hA0 : sectionArea O 0 = 1 := by unfold sectionArea; rw [hsec_O_0, hvol_unionW]; simp
  have hAl : sectionArea O l = 1 := by unfold sectionArea; rw [hsec_O_l, hvol_unionW]; simp
  -- Exact decomposition of `T := transmissionOp k E l O`
  let T := transmissionOp k E l O
  have hsubO : ∀ r : Fin N, Or_set r ⊆ O := fun r => Set.subset_iUnion Or_set r
  let inc0 : ∀ r : Fin N, L2Section k (sectionAt (Or_set r) 0) →L[ℝ] L2Section k (sectionAt O 0) :=
    fun r => inclusionL2 (show sectionAt (Or_set r) 0 ⊆ sectionAt O 0 from fun _ hy => hsubO r hy)
  let incl : ∀ r : Fin N, L2Section k (sectionAt (Or_set r) l) →L[ℝ] L2Section k (sectionAt O l) :=
    fun r => inclusionL2 (show sectionAt (Or_set r) l ⊆ sectionAt O l from fun _ hy => hsubO r hy)
  have hT_decomp : T = ∑ r : Fin N, (incl r).comp ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint) :=
    transmissionOp_disjointUnion hk hl hE hOr_slab hOr_disj
  have hT_comp_r : ∀ r : Fin N,
      transmissionOp k E l (Or_set r) =
        restrictedTransmissionOp k E l (Or_set r) (boxSlab l (a r) (b r)) (hOr_sub_box r) :=
    fun r => transmissionOp_eq_restricted_of_same_interior hk hl hE (hOr_slab r)
      (isBoundedOpenSlab_boxSlab hl (hab r)) (hOr_sub_box r) (hOr_G r)
  -- Step A: Summability of `n ↦ (singularValue T n) ^ q`!
  have hT_summable : Summable (fun n : ℕ => (singularValue T n) ^ q) := by
    let a₀ : Fin k → ℝ := fun _ => 0
    let b₀ : Fin k → ℝ := fun _ => 1
    have hab₀ : ∀ i : Fin k, a₀ i < b₀ i := fun _ => zero_lt_one
    have hbox0_sum := (box_transmissionOp_schattenSum hk hl hE hq0 hab₀).1
    -- All shifted boxes `B_r` have the SAME singular values as `B_0` (same `boxFreq`!)
    have hfreq_eq : ∀ r j, boxFreq (a r) (b r) j = boxFreq a₀ b₀ j := fun r j => by
      unfold boxFreq; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hd : b r i - a r i = 1 := by dsimp [a, b]; split_ifs <;> ring
      simp [hd, a₀, b₀]
    have hsing_box_le : ∀ (r : Fin N) (n : ℕ),
        singularValue ((incl r).comp ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint)) n ≤
          singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) n := by
      intro r n
      -- First bound by `singularValue (transmissionOp k E l (boxSlab l (a r) (b r))) n`
      have hinc_norm : ∀ {S₁ S₂ : Set (Euc k)} (h : S₁ ⊆ S₂), ‖inclusionL2 h‖ ≤ 1 := fun h =>
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h1 : singularValue ((incl r).comp ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint)) n ≤
          singularValue (transmissionOp k E l (Or_set r)) n := by
        calc singularValue ((incl r).comp ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint)) n
            ≤ ‖incl r‖ * singularValue ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint) n :=
              singularValue_ideal_le _ _ _
          _ ≤ 1 * (singularValue (transmissionOp k E l (Or_set r)) n * ‖(inc0 r).adjoint‖) :=
              mul_le_mul (hinc_norm _) (singularValue_comp_right_le _ _ _)
                (singularValue_nonneg _ _) zero_le_one
          _ ≤ singularValue (transmissionOp k E l (Or_set r)) n := by
              rw [ContinuousLinearMap.adjoint.norm_map]
              nlinarith [hinc_norm (show sectionAt (Or_set r) 0 ⊆ sectionAt O 0 from fun _ hy => hsubO r hy),
                singularValue_nonneg (transmissionOp k E l (Or_set r)) n]
      have h2 : singularValue (transmissionOp k E l (Or_set r)) n ≤
          singularValue (transmissionOp k E l (boxSlab l (a r) (b r))) n := by
        rw [hT_comp_r r]
        unfold restrictedTransmissionOp
        have hsub0 : sectionAt (Or_set r) 0 ⊆ sectionAt (boxSlab l (a r) (b r)) 0 :=
          fun _ hy => hOr_sub_box r hy
        have hsubl : sectionAt (Or_set r) l ⊆ sectionAt (boxSlab l (a r) (b r)) l :=
          fun _ hy => hOr_sub_box r hy
        calc singularValue ((inclusionL2 hsubl).adjoint.comp
                ((transmissionOp k E l (boxSlab l (a r) (b r))).comp (inclusionL2 hsub0))) n
            ≤ ‖(inclusionL2 hsubl).adjoint‖ *
                singularValue ((transmissionOp k E l (boxSlab l (a r) (b r))).comp (inclusionL2 hsub0)) n :=
              singularValue_ideal_le _ _ _
          _ ≤ 1 * (singularValue (transmissionOp k E l (boxSlab l (a r) (b r))) n * ‖inclusionL2 hsub0‖) := by
              rw [ContinuousLinearMap.adjoint.norm_map]
              exact mul_le_mul (hinc_norm hsubl) (singularValue_comp_right_le _ _ _)
                (singularValue_nonneg _ _) zero_le_one
          _ ≤ singularValue (transmissionOp k E l (boxSlab l (a r) (b r))) n := by
              nlinarith [hinc_norm hsub0,
                singularValue_nonneg (transmissionOp k E l (boxSlab l (a r) (b r))) n]
      -- Identify `singularValue T_{B_r} n = singularValue T_{B_0} n` via their identical widths!
      have h3 : singularValue (transmissionOp k E l (boxSlab l (a r) (b r))) n =
          singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) n :=
        box_singularValue_eq_of_eq_widths hk hl hE (hab r) hab₀
          (fun i => by dsimp [a, b, a₀, b₀]; split_ifs <;> ring) n
      exact (h1.trans h2).trans h3.le
    have hT_sing_le : ∀ m : ℕ,
        singularValue T m ≤ (N : ℝ) * singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) (m / N) := by
      intro m
      have hdiv_le : N * (m / N) ≤ m := Nat.mul_div_le m N
      calc singularValue T m
          ≤ singularValue T (N * (m / N)) := singularValue_antitone T hdiv_le
        _ = singularValue (∑ r : Fin N, (incl r).comp ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint))
              ((Finset.univ : Finset (Fin N)).card * (m / N)) := by
            rw [hT_decomp, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ r : Fin N, singularValue ((incl r).comp ((transmissionOp k E l (Or_set r)).comp (inc0 r).adjoint)) (m / N) :=
            singularValue_finset_sum_le Finset.univ _ (m / N)
        _ ≤ ∑ _r : Fin N, singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) (m / N) :=
            Finset.sum_le_sum fun r _ => hsing_box_le r (m / N)
        _ = (N : ℝ) * singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) (m / N) := by
            simp
    refine Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (singularValue_nonneg T m) q) (fun m => ?_)
      ((summable_comp_div (fun n => Real.rpow_nonneg (singularValue_nonneg _ n) q) hbox0_sum
        (by omega : 0 < N)).mul_left ((N : ℝ) ^ q))
    calc (singularValue T m) ^ q
        ≤ ((N : ℝ) * singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) (m / N)) ^ q :=
          Real.rpow_le_rpow (singularValue_nonneg T m) (hT_sing_le m) hq0.le
      _ = (N : ℝ) ^ q * (singularValue (transmissionOp k E l (boxSlab l a₀ b₀)) (m / N)) ^ q :=
          Real.mul_rpow hNR_pos.le (singularValue_nonneg _ _)
  -- Step B: Lower bound `c₀ / N ≤ singularValue T j` for all `j < N`!
  have hW_fin : ∀ r : Fin N, volume (W r) < ⊤ := fun r => by
    rw [hvol_W r]; exact ENNReal.ofReal_lt_top
  let ind0 : ∀ r : Fin N, L2Section k (sectionAt (Or_set r) 0) := fun r =>
    ⟨(memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet (1 : ℝ)
      (Or.inr (hW_fin r).ne)).toLp _, by
      show ∀ᵐ y ∂volume, y ∉ sectionAt (Or_set r) 0 → _
      filter_upwards [MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
        (1 : ℝ) (Or.inr (hW_fin r).ne))] with y hy hnot
      rw [hy]; exact Set.indicator_of_notMem (show y ∉ W r by rwa [← hsec_Or_0 r]) _⟩
  let indl : ∀ r : Fin N, L2Section k (sectionAt (Or_set r) l) := fun r =>
    ⟨(memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet (1 : ℝ)
      (Or.inr (hW_fin r).ne)).toLp _, by
      show ∀ᵐ y ∂volume, y ∉ sectionAt (Or_set r) l → _
      filter_upwards [MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
        (1 : ℝ) (Or.inr (hW_fin r).ne))] with y hy hnot
      rw [hy]; exact Set.indicator_of_notMem (show y ∉ W r by rwa [← hsec_Or_l r]) _⟩
  let v : Fin N → L2Section k (sectionAt O 0) := fun r => Real.sqrt (N : ℝ) • inc0 r (ind0 r)
  let w : Fin N → L2Section k (sectionAt O l) := fun r => Real.sqrt (N : ℝ) • incl r (indl r)
  have hind_norm_sq : ∀ r : Fin N, ‖ind0 r‖ ^ 2 = 1 / (N : ℝ) ∧ ‖indl r‖ ^ 2 = 1 / (N : ℝ) := by
    intro r
    have hcalc : ∫ y : Euc k,
        ((memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet (1 : ℝ)
          (Or.inr (hW_fin r).ne)).toLp _ : Euc k → ℝ) y *
        ((memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet (1 : ℝ)
          (Or.inr (hW_fin r).ne)).toLp _ : Euc k → ℝ) y = 1 / (N : ℝ) := by
      have hae : (fun y : Euc k =>
          ((memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet (1 : ℝ)
            (Or.inr (hW_fin r).ne)).toLp _ : Euc k → ℝ) y *
          ((memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet (1 : ℝ)
            (Or.inr (hW_fin r).ne)).toLp _ : Euc k → ℝ) y) =ᵐ[volume]
          (openBox (wA r) (wB r)).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin r).ne))] with y hy
        rw [hy]; by_cases hmem : y ∈ openBox (wA r) (wB r) <;> simp [hmem]
      rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_openBox (wA r) (wB r)),
        smul_eq_mul, Measure.real, show volume (openBox (wA r) (wB r)) = volume (W r) from rfl,
        hvol_W r, ENNReal.toReal_ofReal (by positivity), mul_one]
    constructor
    · rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]; exact hcalc
    · rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]; exact hcalc
  have hv_orth : Orthonormal ℝ v := by
    refine ⟨fun r => ?_, fun {r s} hrs => ?_⟩
    · have hsq : ‖v r‖ ^ 2 = 1 := by
        dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hNR_pos.le]
        change (N : ℝ) * ‖ind0 r‖ ^ 2 = 1
        rw [(hind_norm_sq r).1, mul_one_div_cancel hNR_pos.ne']
      nlinarith [norm_nonneg (v r)]
    · change ⟪v r, v s⟫ = 0
      rw [inner_L2Section_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(v r).2, (v s).2,
        Lp.coeFn_smul (Real.sqrt (N : ℝ)) (inc0 r (ind0 r) : L2Plane k),
        Lp.coeFn_smul (Real.sqrt (N : ℝ)) (inc0 s (ind0 s) : L2Plane k),
        MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin r).ne)),
        MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA s) (wB s)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin s).ne))] with y _ _ hvr hvs hmr hms
      change ((Real.sqrt (N : ℝ) • (inc0 r (ind0 r) : L2Plane k) : L2Plane k) : Euc k → ℝ) y *
        ((Real.sqrt (N : ℝ) • (inc0 s (ind0 s) : L2Plane k) : L2Plane k) : Euc k → ℝ) y = 0
      rw [hvr, hvs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      change (Real.sqrt (N : ℝ) * ((memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin r).ne)).toLp _ : Euc k → ℝ) y) *
        (Real.sqrt (N : ℝ) * ((memLp_indicator_const 2 (measurableSet_openBox (wA s) (wB s)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin s).ne)).toLp _ : Euc k → ℝ) y) = 0
      rw [hmr, hms]
      by_cases hyr : y ∈ openBox (wA r) (wB r)
      · have hns : y ∉ openBox (wA s) (wB s) := fun hs => Set.disjoint_left.mp (hW_disj hrs) hyr hs
        simp [hyr, hns]
      · simp [hyr]
  have hw_orth : Orthonormal ℝ w := by
    refine ⟨fun r => ?_, fun {r s} hrs => ?_⟩
    · have hsq : ‖w r‖ ^ 2 = 1 := by
        dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hNR_pos.le]
        change (N : ℝ) * ‖indl r‖ ^ 2 = 1
        rw [(hind_norm_sq r).2, mul_one_div_cancel hNR_pos.ne']
      nlinarith [norm_nonneg (w r)]
    · change ⟪w r, w s⟫ = 0
      rw [inner_L2Section_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [
        Lp.coeFn_smul (Real.sqrt (N : ℝ)) (incl r (indl r) : L2Plane k),
        Lp.coeFn_smul (Real.sqrt (N : ℝ)) (incl s (indl s) : L2Plane k),
        MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin r).ne)),
        MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_openBox (wA s) (wB s)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin s).ne))] with y hwr hws hmr hms
      change ((Real.sqrt (N : ℝ) • (incl r (indl r) : L2Plane k) : L2Plane k) : Euc k → ℝ) y *
        ((Real.sqrt (N : ℝ) • (incl s (indl s) : L2Plane k) : L2Plane k) : Euc k → ℝ) y = 0
      rw [hwr, hws, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      change (Real.sqrt (N : ℝ) * ((memLp_indicator_const 2 (measurableSet_openBox (wA r) (wB r)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin r).ne)).toLp _ : Euc k → ℝ) y) *
        (Real.sqrt (N : ℝ) * ((memLp_indicator_const 2 (measurableSet_openBox (wA s) (wB s)).nullMeasurableSet
          (1 : ℝ) (Or.inr (hW_fin s).ne)).toLp _ : Euc k → ℝ) y) = 0
      rw [hmr, hms]
      by_cases hyr : y ∈ openBox (wA r) (wB r)
      · have hns : y ∉ openBox (wA s) (wB s) := fun hs => Set.disjoint_left.mp (hW_disj hrs) hyr hs
        simp [hyr, hns]
      · simp [hyr]
  -- Adjoint orthogonality: `(inc0 t).adjoint (inc0 s x) = if t = s then x else 0`
  have hinc0_adj_self : ∀ (r : Fin N) (x : L2Section k (sectionAt (Or_set r) 0)),
      (inc0 r).adjoint (inc0 r x) = x := fun r x => by
    apply ext_inner_left ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  have hinc0_adj_ne : ∀ {t s : Fin N}, t ≠ s →
      ∀ (x : L2Section k (sectionAt (Or_set s) 0)), (inc0 t).adjoint (inc0 s x) = 0 := by
    intro t s hts x
    apply ext_inner_left ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, inner_L2Section_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [z.2, x.2] with y hz hx
    change (z : Euc k → ℝ) y * (x : Euc k → ℝ) y = 0
    by_cases hy : y ∈ W t
    · have hns : y ∉ sectionAt (Or_set s) 0 := by rw [hsec_Or_0]; exact fun hs => Set.disjoint_left.mp (hW_disj hts) hy hs
      rw [hx hns, mul_zero]
    · have hnt : y ∉ sectionAt (Or_set t) 0 := by rwa [hsec_Or_0]
      rw [hz hnt, zero_mul]
  have hincl_adj_self : ∀ (r : Fin N) (x : L2Section k (sectionAt (Or_set r) l)),
      (incl r).adjoint (incl r x) = x := fun r x => by
    apply ext_inner_left ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  have hincl_adj_ne : ∀ {t s : Fin N}, t ≠ s →
      ∀ (x : L2Section k (sectionAt (Or_set s) l)), (incl t).adjoint (incl s x) = 0 := by
    intro t s hts x
    apply ext_inner_left ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, inner_L2Section_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [z.2, x.2] with y hz hx
    change (z : Euc k → ℝ) y * (x : Euc k → ℝ) y = 0
    by_cases hy : y ∈ W t
    · have hns : y ∉ sectionAt (Or_set s) l := by rw [hsec_Or_l]; exact fun hs => Set.disjoint_left.mp (hW_disj hts) hy hs
      rw [hx hns, mul_zero]
    · have hnt : y ∉ sectionAt (Or_set t) l := by rwa [hsec_Or_l]
      rw [hz hnt, zero_mul]
  -- Evaluate `⟪w r, T (v s)⟫`
  have hT_vw : ∀ r s : Fin N,
      ⟪w r, T (v s)⟫ = if r = s then (N : ℝ) * ⟪indl r, transmissionOp k E l (Or_set r) (ind0 r)⟫ else 0 := by
    intro r s
    have hsum_apply : T (v s) = ∑ t : Fin N,
        (incl t) (transmissionOp k E l (Or_set t) ((inc0 t).adjoint (v s))) := by
      rw [hT_decomp]
      exact clm_finset_sum_apply Finset.univ _ (v s)
    rw [hsum_apply, inner_sum]
    have hterm : ∀ t : Fin N,
        ⟪w r, (incl t) (transmissionOp k E l (Or_set t) ((inc0 t).adjoint (v s)))⟫ =
        if t = s ∧ r = s then (N : ℝ) * ⟪indl r, transmissionOp k E l (Or_set r) (ind0 r)⟫ else 0 := by
      intro t
      dsimp only [v, w]
      rw [map_smul, map_smul, map_smul, inner_L2Section_smul_left, inner_L2Section_smul_right,
        ← ContinuousLinearMap.adjoint_inner_left]
      by_cases hts : t = s
      · subst hts
        rw [hinc0_adj_self t]
        by_cases hrt : r = t
        · subst hrt
          rw [ite_eq_left ⟨rfl, rfl⟩, hincl_adj_self r, ← mul_assoc, Real.mul_self_sqrt hNR_pos.le]
        · rw [ite_eq_right (fun h => hrt h.2), hincl_adj_ne (Ne.symm hrt), inner_zero_left, mul_zero, mul_zero]
      · rw [ite_eq_right (fun h => hts h.1), hinc0_adj_ne hts, map_zero, inner_zero_right, mul_zero, mul_zero]
    simp_rw [hterm]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, Finset.sum_eq_single r]
      · simp
      · intro t _ htr; simp [htr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · rw [ite_eq_right hrs]
      refine Finset.sum_eq_zero fun t _ => by simp [hrs]
  -- Lower bound `⟪indl r, transmissionOp k E l (Or_set r) (ind0 r)⟫ ≥ c₀ / N²`!
  have hdiag_lb : ∀ r : Fin N, c₀ / (N : ℝ) ≤ ⟪w r, T (v r)⟫ := by
    intro r
    rw [hT_vw r r, ite_eq_left rfl, hT_comp_r r]
    simp only [restrictedTransmissionOp, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hbox_eq := box_transmissionOp_indicator_inner hk hl hE (hab r)
      (measurableSet_openBox (wA r) (wB r)) (hW_sub_Q r)
    have hinner_eq :
        ⟪inclusionL2 (show sectionAt (Or_set r) l ⊆ sectionAt (boxSlab l (a r) (b r)) l from fun _ hy => hOr_sub_box r hy) (indl r),
          transmissionOp k E l (boxSlab l (a r) (b r))
            (inclusionL2 (show sectionAt (Or_set r) 0 ⊆ sectionAt (boxSlab l (a r) (b r)) 0 from fun _ hy => hOr_sub_box r hy) (ind0 r))⟫ =
        ∫ p in W r ×ˢ W r, genBoxKernel E l (a r) (b r) p.1 p.2 := by
      convert hbox_eq using 2
      · exact Subtype.ext rfl
      · congr 1
    rw [hinner_eq]
    -- Pointwise lower bound `c₀ ≤ genBoxKernel E l (a r) (b r) p.1 p.2` on `W r ×ˢ W r`!
    have hK_shift : ∀ p ∈ W r ×ˢ W r, c₀ ≤ genBoxKernel E l (a r) (b r) p.1 p.2 := by
      intro p hp
      let z₁ : Euc k := WithLp.toLp 2 fun i => p.1 i - a r i
      let z₂ : Euc k := WithLp.toLp 2 fun i => p.2 i - a r i
      have hK_eq : genBoxKernel E l (a r) (b r) p.1 p.2 =
          genBoxKernel E l (fun _ => 0) (fun _ => 1) z₁ z₂ := by
        unfold genBoxKernel
        refine tsum_congr fun j => ?_
        have hbf : boxFreq (a r) (b r) j = boxFreq (fun _ => 0) (fun _ => 1) j := by
          unfold boxFreq; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          have hd : b r i - a r i = 1 := by dsimp [a, b]; split_ifs <;> ring
          simp [hd]
        have hbs : ∀ (y z : Euc k), (∀ i, z i = y i - a r i) →
            boxSine (a r) (b r) j y = boxSine (fun _ => 0) (fun _ => 1) j z := by
          intro y z hz
          rw [boxSine_eq_prod_sine1d, boxSine_eq_prod_sine1d]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hd : b r i - a r i = 1 := by dsimp [a, b]; split_ifs <;> ring
          simp [sine1d, hd, hz i]
        rw [hbf, hbs p.1 z₁ (fun _ => rfl), hbs p.2 z₂ (fun _ => rfl)]
      rw [hK_eq]
      refine hK_lb z₁ z₂ (fun i => ?_) (fun i => ?_)
      · have hi := hp.1 i
        dsimp [z₁, wA, wB] at hi ⊢
        rw [abs_lt]; constructor <;> linarith [hi.1, hi.2, hrN_lt_δ]
      · have hi := hp.2 i
        dsimp [z₂, wA, wB] at hi ⊢
        rw [abs_lt]; constructor <;> linarith [hi.1, hi.2, hrN_lt_δ]
    have hW_meas : MeasurableSet (W r ×ˢ W r) :=
      (measurableSet_openBox (wA r) (wB r)).prod (measurableSet_openBox (wA r) (wB r))
    have hWW_vol : (volume (W r ×ˢ W r)).toReal = (1 / (N : ℝ)) ^ 2 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_W r,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), sq]
    have hWW_fin : volume (W r ×ˢ W r) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (hW_fin r) (hW_fin r)
    have hK_int : IntegrableOn (fun p : Euc k × Euc k => genBoxKernel E l (a r) (b r) p.1 p.2) (W r ×ˢ W r) :=
      genBoxKernel_integrableOn hl hE (hab r) hWW_fin
    have hint_lb : c₀ * (1 / (N : ℝ)) ^ 2 ≤ ∫ p in W r ×ˢ W r, genBoxKernel E l (a r) (b r) p.1 p.2 := by
      calc c₀ * (1 / (N : ℝ)) ^ 2
          = ∫ _p in W r ×ˢ W r, c₀ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hWW_vol, mul_comm]
        _ ≤ ∫ p in W r ×ˢ W r, genBoxKernel E l (a r) (b r) p.1 p.2 :=
            setIntegral_mono_on (integrableOn_const hWW_fin.ne) hK_int hW_meas hK_shift
    calc c₀ / (N : ℝ) = (N : ℝ) * (c₀ * (1 / (N : ℝ)) ^ 2) := by field_simp [hNR_pos.ne']
      _ ≤ (N : ℝ) * ∫ p in W r ×ˢ W r, genBoxKernel E l (a r) (b r) p.1 p.2 :=
          mul_le_mul_of_nonneg_left hint_lb hNR_pos.le
  -- Apply `singularValue_ge_of_biorthonormal_diag` with `N = (N - 1) + 1`!
  have hsing_lb : ∀ j < N, c₀ / (N : ℝ) ≤ singularValue T j := by
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
    let eN : Fin ((N - 1) + 1) ≃ Fin N := finCongr hN_eq
    have hle := singularValue_ge_of_biorthonormal_diag T (by positivity : 0 ≤ c₀ / (N : ℝ))
      (v ∘ eN) (hv_orth.comp eN eN.injective)
      (w ∘ eN) (hw_orth.comp eN eN.injective)
      (fun i j hij => by
        simp only [Function.comp_apply]
        rw [hT_vw (eN i) (eN j), ite_eq_right (fun h => hij (eN.injective h))])
      (fun i => by simp only [Function.comp_apply]; exact hdiag_lb (eN i))
    intro j hj
    exact hle j (by omega)
  -- Final Schatten lower bound!
  refine ⟨O, hO_slab, hA0, hAl, ?_⟩
  rw [hA0, hAl, mul_one, Real.sqrt_one, mul_one]
  have hpow_eq : (N : ℝ) * (c₀ / (N : ℝ)) ^ q = c₀ ^ q * (N : ℝ) ^ (1 - q) := by
    rw [Real.div_rpow hc₀_pos.le hNR_pos.le, ← mul_div_assoc, mul_comm (N : ℝ), mul_div_assoc,
      Real.rpow_sub hNR_pos, Real.rpow_one]
  have hsum_ge : c₀ ^ q * (N : ℝ) ^ (1 - q) ≤ schattenSum T q := by
    unfold schattenSum
    calc c₀ ^ q * (N : ℝ) ^ (1 - q)
        = (N : ℝ) * (c₀ / (N : ℝ)) ^ q := hpow_eq.symm
      _ = ∑ _j ∈ Finset.range N, (c₀ / (N : ℝ)) ^ q := by simp
      _ ≤ ∑ j ∈ Finset.range N, (singularValue T j) ^ q :=
          Finset.sum_le_sum fun j hj =>
            Real.rpow_le_rpow (by positivity) (hsing_lb j (Finset.mem_range.mp hj)) hq0.le
      _ ≤ ∑' j : ℕ, (singularValue T j) ^ q :=
          hT_summable.sum_le_tsum (Finset.range N) fun j _ =>
            Real.rpow_nonneg (singularValue_nonneg T j) q
  exact lt_of_lt_of_le hN_gt hsum_ge

/-! ## Section 6: Main Theorem -/

/-- **Theorem 1 (`th:sum`), sharpness and failure for `0 < q < 1`**:
both constants in `eq:sum` and `eq:ends` are sharp for every `k ≥ 1`, `l > 0`, `E < π²/l²`
in the stated ranges; and for every `0 < q < 1`, `eq:ends` fails even with an arbitrary fixed
constant multiplying its right-hand side. -/
theorem theorem_1_sharp_and_smallPower :
    SlabTransmission.Statements.Theorem_1_Sharp_And_SmallPower_Prop :=
  ⟨by intro k hk l E q ε hl hE hq hε; exact sharpness_part1 hk hl hE hq hε,
   by intro k hk l E q C hl hE hq0 hq1; exact smallPower_part2 hk hl hE hq0 hq1⟩

end SlabTransmission.Sharpness
end
