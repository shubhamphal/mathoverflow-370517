module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Disproof of Universal Homogeneous Cubic Polynomials on the Euclidean Sphere (MO #370517)

Let `B_{d, n}` denote the set of real homogeneous polynomials `f ∈ ℝ[x₁, ..., xₙ]_d` of degree
`d` satisfying `|f(x)| ≤ 1` for all `x ∈ ℝⁿ` with `‖x‖ = 1`. MathOverflow question #370517 asks
whether for `d = 3` and every `n : ℕ`, there exist `N : ℕ` and a universal polynomial
`F ∈ B_{3, N}` such that every `f ∈ B_{3, n}` admits a linear isometry `U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ` with
`f = F ∘ U`.

We resolve MathOverflow #370517 in the negative, and in fact establish a dimensional dichotomy:
1. (`Mathoverflow370517.not_exists_universal_cubic`, `Mathoverflow370517.mathoverflow_370517`):
   For every `n ≥ 6`, no such `N` and `F ∈ B_{3, N}` exist.
   On `ℂ³ ≅ ℝ⁶`, the normalized complex Hesse pencil
   `f_t(z) = (3√3 / √(t² + 3t + 9)) Re(z₁³ + z₂³ + z₃³ - t z₁ z₂ z₃)` (`t ≥ 30`) lies in
   `B_{3, 6}` and attains `+1` on an explicit 18-point orbit whose real quadratic vanishing ideal
   consists exclusively of `ω`-invariant forms (`ω = (-1 + i√3)/2`). Averaging over `⟨ω⟩` makes
   every normal Stiefel variation apolar-orthogonal to `f_t`, so every isometric lift of `f_t` is
   a critical point of the smooth Gram-Schmidt composition `ι ∘ Φ_F ∘ GS`, contradicting the
   `C^∞` Morse-Sard theorem because `ι(f_t) = 648(18 + t²)/(t² + 3t + 9)` covers the
   nondegenerate interval `[22032/37, 36936/61]` on `[30, 39]`.
2. (`Mathoverflow370517.exists_universal_cubic_le_two`): Conversely, for every `n ≤ 2`, a
   universal cubic polynomial `F ∈ B_{3, N}` does exist; in particular, for `n = 2`, Cartan's
   isoparametric cubic `F(X, z₅, z₆) = √6 tr(X³)` on `Sym₃⁰(ℝ) ⊕ ℝ²` (`N = 7`) is universal
   for `B_{3, 2}`.
-/

namespace Mathoverflow370517

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- The set `B_{d,n}` of real homogeneous polynomials of degree `d` in `n` variables
bounded in absolute value by `1` on the Euclidean unit sphere. -/
def IsBoundedHomog (d n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |MvPolynomial.eval (fun i => x i) f| ≤ 1

/-! ### Section 1. Smooth Morse-Sard theorem for real-valued functions on `ℝ^D` -/

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private noncomputable def eVec {k : ℕ} (i : Fin k) : Euc k :=
  EuclideanSpace.single i (1 : ℝ)

private lemma eVec_apply {k : ℕ} (i j : Fin k) :
    eVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [eVec, eq_comm]

private lemma inner_eVec {k : ℕ} (i j : Fin k) :
    @inner ℝ (Euc k) _ (eVec i) (eVec j) = if i = j then (1 : ℝ) else 0 := by
  simp [eVec, EuclideanSpace.inner_single_right, eq_comm]

private lemma euc_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Euc k) (j : Fin k) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma sum_smul_eVec {k : ℕ} (x : Euc k) :
    ∑ i : Fin k, x i • eVec i = x := by
  ext j
  simp [eVec_apply]

private lemma norm_sub_le_of_mem_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x z w : E} (hw : w ∈ segment ℝ x z) :
    ‖w - x‖ ≤ ‖z - x‖ := by
  rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : a • x + b • z - x = b • (z - x) := by
    calc
      a • x + b • z - x = a • x + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = b • (z - x) := by rw [add_smul, smul_sub]; abel
  rw [h1, norm_smul, Real.norm_of_nonneg hb]
  have hb1 : b ≤ 1 := by linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hb1

private lemma eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma taylor_vanishing_iteratedFDeriv {D : ℕ} {g : Euc D → ℝ} {x₀ : Euc D}
    {R C : ℝ} (hC : 0 ≤ C) (hg : ContDiffOn ℝ ∞ g (Metric.ball x₀ R))
    (hbound : ∀ z ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ (D + 1) g z‖ ≤ C)
    {x : Euc D} (hx : x ∈ Metric.ball x₀ R)
    (hvan : ∀ j : ℕ, 1 ≤ j → j ≤ D → iteratedFDeriv ℝ j g x = 0) :
    ∀ m : ℕ, m ≤ D → ∀ z ∈ Metric.ball x₀ R,
      ‖iteratedFDeriv ℝ (D + 1 - m) g z‖ ≤ C * ‖z - x‖ ^ m := by
  have hconv : Convex ℝ (Metric.ball x₀ R) := convex_ball x₀ R
  have hopen : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  intro m
  induction m with
  | zero =>
    intro _ z hz
    simpa using hbound z hz
  | succ m ih =>
    intro hm z hz
    have hmD : m ≤ D := Nat.le_of_succ_le hm
    set q : ℕ := D - m with hq_def
    have hq1 : 1 ≤ q := by omega
    have hqD : q ≤ D := by omega
    have hsub1 : D + 1 - (m + 1) = q := by omega
    have hsub0 : q + 1 = D + 1 - m := by omega
    rw [hsub1]
    have hdiff : ∀ w ∈ Metric.ball x₀ R,
        DifferentiableAt ℝ (iteratedFDeriv ℝ q g) w := by
      intro w hw
      have hcd : ContDiffAt ℝ ∞ g w := hg.contDiffAt (hopen.mem_nhds hw)
      have hle : ((q + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
        exact WithTop.coe_le_coe.mpr le_top
      exact (hcd.of_le hle).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self q)
    have hseg : segment ℝ x z ⊆ Metric.ball x₀ R := hconv.segment_subset hx hz
    have hfbound : ∀ w ∈ segment ℝ x z,
        ‖fderiv ℝ (iteratedFDeriv ℝ q g) w‖ ≤ C * ‖z - x‖ ^ m := by
      intro w hw
      have hwB : w ∈ Metric.ball x₀ R := hseg hw
      rw [norm_fderiv_iteratedFDeriv, hsub0]
      refine (ih hmD w hwB).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hw) m) hC
    have hstep := (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hdiff w (hseg hw)).hasFDerivAt.hasFDerivWithinAt)
      hfbound (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    rw [hvan q hq1 hqD, sub_zero] at hstep
    calc
      ‖iteratedFDeriv ℝ q g z‖ ≤ C * ‖z - x‖ ^ m * ‖z - x‖ := hstep
      _ = C * ‖z - x‖ ^ (m + 1) := by ring

private lemma taylor_vanishing_bound {D : ℕ} {g : Euc D → ℝ} {x₀ : Euc D}
    {R C : ℝ} (hC : 0 ≤ C) (hg : ContDiffOn ℝ ∞ g (Metric.ball x₀ R))
    (hbound : ∀ z ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ (D + 1) g z‖ ≤ C)
    {x y : Euc D} (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R)
    (hvan : ∀ j : ℕ, 1 ≤ j → j ≤ D → iteratedFDeriv ℝ j g x = 0) :
    |g y - g x| ≤ C * ‖y - x‖ ^ (D + 1) := by
  have h1 := taylor_vanishing_iteratedFDeriv hC hg hbound hx hvan D le_rfl
  have hsub : D + 1 - D = 1 := by omega
  rw [hsub] at h1
  have hconv : Convex ℝ (Metric.ball x₀ R) := convex_ball x₀ R
  have hopen : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  have hseg : segment ℝ x y ⊆ Metric.ball x₀ R := hconv.segment_subset hx hy
  have hfbound : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ g w‖ ≤ C * ‖y - x‖ ^ D := by
    intro w hw
    have hwB : w ∈ Metric.ball x₀ R := hseg hw
    rw [← norm_iteratedFDeriv_one]
    refine (h1 w hwB).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hw) D) hC
  have hstep := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => ((hg.contDiffAt (hopen.mem_nhds (hseg hw))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hfbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at hstep
  calc
    |g y - g x| ≤ C * ‖y - x‖ ^ D * ‖y - x‖ := hstep
    _ = C * ‖y - x‖ ^ (D + 1) := by ring

private def boxAt {D : ℕ} (x₀ : Euc D) (r : ℝ) : Set (Euc D) :=
  {x : Euc D | ∀ i : Fin D, |x i - x₀ i| ≤ r}

private lemma isCompact_boxAt {D : ℕ} (x₀ : Euc D) (r : ℝ) :
    IsCompact (boxAt x₀ r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hq : boxAt x₀ r = ⋂ i : Fin D, {x : Euc D | |x i - x₀ i| ≤ r} := by
      ext x
      simp [boxAt]
    rw [hq]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
  · rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨Real.sqrt (D : ℝ) * max r 0, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hrm : 0 ≤ max r 0 := le_max_right r 0
    have hsq : ‖x - x₀‖ ^ 2 ≤ (Real.sqrt (D : ℝ) * max r 0) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc
        ∑ i : Fin D, ‖(x - x₀) i‖ ^ 2
            ≤ ∑ _i : Fin D, (max r 0) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact sq_le_sq.mpr (by
                rw [abs_abs, abs_of_nonneg hrm]
                exact (hx i).trans (le_max_left r 0))
        _ = (D : ℝ) * (max r 0) ^ 2 := by simp
        _ = (Real.sqrt (D : ℝ) * max r 0) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hrm)

private lemma boxAt_subset_ball {D : ℕ} (x₀ : Euc D) {r R : ℝ} (hr : 0 < r)
    (hrR : Real.sqrt (D : ℝ) * r < R) :
    boxAt x₀ r ⊆ Metric.ball x₀ R := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x - x₀‖ ^ 2 ≤ (Real.sqrt (D : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      ∑ i : Fin D, ‖(x - x₀) i‖ ^ 2
          ≤ ∑ _i : Fin D, r ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hr]; exact hx i)
      _ = (D : ℝ) * r ^ 2 := by simp
      _ = (Real.sqrt (D : ℝ) * r) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
  exact lt_of_le_of_lt
    (le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hr.le)) hrR

private lemma boxAt_mem_nhds {D : ℕ} (x₀ : Euc D) {r : ℝ} (hr : 0 < r) :
    boxAt x₀ r ∈ nhds x₀ := by
  refine Metric.ball_mem_nhds x₀ hr |> Filter.mem_of_superset <| fun x hx i => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hi : |x i - x₀ i| ≤ ‖x - x₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
  exact hi.trans hx.le

private def critOrder {D : ℕ} (g : Euc D → ℝ) (Ω : Set (Euc D)) (k : ℕ) : Set (Euc D) :=
  {x : Euc D | x ∈ Ω ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j g x = 0}

private lemma volume_image_critOrder_top_local {D : ℕ} {g : Euc D → ℝ}
    {Ω : Set (Euc D)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (x₀ : Euc D)
    (hx₀ : x₀ ∈ Ω) :
    ∃ U ∈ nhds x₀, volume (g '' (critOrder g Ω D ∩ U)) = 0 := by
  obtain ⟨R, hR, hBR⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) + 1 := by positivity
  set r : ℝ := R / (2 * (Real.sqrt (D : ℝ) + 1))
  have hr : 0 < r := div_pos hR (by positivity)
  have hrR : Real.sqrt (D : ℝ) * r < R / 2 := by
    have h1 : Real.sqrt (D : ℝ) < Real.sqrt (D : ℝ) + 1 := lt_add_one _
    calc
      Real.sqrt (D : ℝ) * r
          < (Real.sqrt (D : ℝ) + 1) * (R / (2 * (Real.sqrt (D : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right h1 hr
      _ = R / 2 := by field_simp
  have hKball : boxAt x₀ r ⊆ Metric.ball x₀ (R / 2) :=
    boxAt_subset_ball x₀ hr hrR
  have hball_sub : Metric.closedBall x₀ (R / 2) ⊆ Ω := fun z hz =>
    hBR (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))
  have hcont_norm : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (D + 1) g z‖)
      (Metric.closedBall x₀ (R / 2)) := by
    refine Continuous.comp_continuousOn continuous_norm ?_
    intro z hz
    have hcd : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hΩ.mem_nhds (hball_sub hz))
    have hle : ((D + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    exact (hcd.continuousAt_iteratedFDeriv hle).continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x₀ (R / 2)).exists_bound_of_continuousOn
    hcont_norm
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ z ∈ Metric.ball x₀ (R / 2),
      ‖iteratedFDeriv ℝ (D + 1) g z‖ ≤ C := fun z hz => by
    have h := hC₀ z (Metric.ball_subset_closedBall hz)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left C₀ 0)
  have hgB : ContDiffOn ℝ ∞ g (Metric.ball x₀ (R / 2)) :=
    hg.mono (fun z hz => hball_sub (Metric.ball_subset_closedBall hz))
  refine ⟨boxAt x₀ r, boxAt_mem_nhds x₀ hr, ?_⟩
  set L : ℝ := 2 * r * Real.sqrt (D : ℝ)
  have hL : 0 ≤ L := by positivity
  set K : ℝ := 2 * C * L ^ (D + 1)
  have hK_nonneg : 0 ≤ K := by positivity
  have hle_m : ∀ m : ℕ, 1 ≤ m →
      volume (g '' (critOrder g Ω D ∩ boxAt x₀ r)) ≤ ENNReal.ofReal (K / (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let subcube : (Fin D → Fin m) → Set (Euc D) := fun α =>
      {y : Euc D | ∀ i : Fin D,
        x₀ i - r + (2 * r / (m : ℝ)) * (α i : ℝ) ≤ y i ∧
        y i ≤ x₀ i - r + (2 * r / (m : ℝ)) * ((α i : ℝ) + 1)}
    have hcover : critOrder g Ω D ∩ boxAt x₀ r ⊆
        ⋃ α : Fin D → Fin m, critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α) := by
      intro y ⟨hyC, hyB⟩
      rw [mem_iUnion]
      have hex : ∀ i : Fin D, ∃ k : Fin m,
          x₀ i - r + (2 * r / (m : ℝ)) * (k : ℝ) ≤ y i ∧
          y i ≤ x₀ i - r + (2 * r / (m : ℝ)) * ((k : ℝ) + 1) := by
        intro i
        have hyi := abs_le.mp (hyB i)
        set t : ℝ := (y i - (x₀ i - r)) / (2 * r / (m : ℝ))
        have hstep_pos : 0 < 2 * r / (m : ℝ) := div_pos (by linarith) hm_pos
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hstep_pos.le
        have htm : t ≤ (m : ℝ) := by
          rw [div_le_iff₀ hstep_pos]
          have h1 : (m : ℝ) * (2 * r / (m : ℝ)) = 2 * r := by field_simp
          linarith
        set k0 : ℕ := min (Nat.floor t) (m - 1)
        have hk0_lt : k0 < m := by omega
        refine ⟨⟨k0, hk0_lt⟩, ?_, ?_⟩
        · have hk0_le : (k0 : ℝ) ≤ t := by
            have hle : k0 ≤ Nat.floor t := Nat.min_le_left _ _
            exact (Nat.cast_le.mpr hle).trans (Nat.floor_le ht0)
          have hmul := mul_le_mul_of_nonneg_left hk0_le hstep_pos.le
          have hcancel : (2 * r / (m : ℝ)) * t = y i - (x₀ i - r) :=
            mul_div_cancel₀ _ hstep_pos.ne'
          linarith
        · have ht_le : t ≤ (k0 : ℝ) + 1 := by
            rcases le_or_gt (Nat.floor t) (m - 1) with hfl | hfl
            · have heq : k0 = Nat.floor t := Nat.min_eq_left hfl
              rw [heq]
              exact (Nat.lt_floor_add_one t).le
            · have heq : k0 = m - 1 := Nat.min_eq_right hfl.le
              have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hm
              rw [heq, hm1]
              exact htm
          have hmul := mul_le_mul_of_nonneg_left ht_le hstep_pos.le
          have hcancel : (2 * r / (m : ℝ)) * t = y i - (x₀ i - r) :=
            mul_div_cancel₀ _ hstep_pos.ne'
          linarith
      choose α hα using hex
      exact ⟨α, hyC, hyB, hα⟩
    set δ : ℝ := C * (L / (m : ℝ)) ^ (D + 1)
    have hcell : ∀ α : Fin D → Fin m,
        volume (g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α))) ≤
          ENNReal.ofReal (2 * δ) := by
      intro α
      by_cases hne : (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α)).Nonempty
      · rcases hne with ⟨x, hxC, hxB, hxS⟩
        have hsub : g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α)) ⊆
            Icc (g x - δ) (g x + δ) := by
          rintro _ ⟨y, ⟨_, hyB, hyS⟩, rfl⟩
          have hnorm : ‖y - x‖ ≤ L / (m : ℝ) := by
            have hstep_nn : 0 ≤ 2 * r / (m : ℝ) := div_nonneg (by linarith) hm_pos.le
            have hLm : 0 ≤ L / (m : ℝ) := div_nonneg hL hm_pos.le
            have hsq : ‖y - x‖ ^ 2 ≤ (L / (m : ℝ)) ^ 2 := by
              rw [EuclideanSpace.norm_eq,
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              calc
                ∑ i : Fin D, ‖(y - x) i‖ ^ 2
                    ≤ ∑ _i : Fin D, (2 * r / (m : ℝ)) ^ 2 := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      rw [PiLp.sub_apply, Real.norm_eq_abs]
                      have hxi := hxS i
                      have hyi := hyS i
                      have habs : |y i - x i| ≤ 2 * r / (m : ℝ) :=
                        abs_le.mpr ⟨by linarith, by linarith⟩
                      exact sq_le_sq.mpr (by
                        rw [abs_abs, abs_of_nonneg hstep_nn]; exact habs)
                _ = (D : ℝ) * (2 * r / (m : ℝ)) ^ 2 := by simp
                _ = (L / (m : ℝ)) ^ 2 := by
                      have hd2 : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) :=
                        Real.sq_sqrt (Nat.cast_nonneg D)
                      simp only [L, div_pow, mul_pow, hd2]
                      ring
            exact le_of_sq_le_sq hsq hLm
          have htay := taylor_vanishing_bound hC hgB hbound
            (hKball hxB) (hKball hyB) hxC.2
          have hle : |g y - g x| ≤ δ := htay.trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hnorm (D + 1)) hC)
          have habs := abs_le.mp hle
          exact ⟨by linarith, by linarith⟩
        refine (measure_mono hsub).trans ?_
        rw [Real.volume_Icc]
        have hring : g x + δ - (g x - δ) = 2 * δ := by ring
        rw [hring]
      · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, measure_empty]
        exact zero_le
    have h1 : g '' (critOrder g Ω D ∩ boxAt x₀ r) ⊆
        ⋃ α : Fin D → Fin m, g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α)) := by
      rw [← image_iUnion]
      exact image_mono hcover
    calc
      volume (g '' (critOrder g Ω D ∩ boxAt x₀ r))
          ≤ ∑ α : Fin D → Fin m,
              volume (g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α))) :=
            (measure_mono h1).trans (measure_iUnion_fintype_le volume _)
      _ ≤ ∑ _α : Fin D → Fin m, ENNReal.ofReal (2 * δ) :=
            Finset.sum_le_sum fun α _ => hcell α
      _ = ENNReal.ofReal (((m ^ D : ℕ) : ℝ) * (2 * δ)) := by
            have hcard : (Finset.univ : Finset (Fin D → Fin m)).card = m ^ D := by
              simp [Fintype.card_fin]
            rw [Finset.sum_const, hcard, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast (m ^ D),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg (m ^ D))]
      _ = ENNReal.ofReal (K / (m : ℝ)) := by
            congr 1
            have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
            rw [Nat.cast_pow]
            simp only [δ, K]
            rw [div_pow, pow_succ]
            field_simp; ring
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε_top : (ε : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hε_real : 0 < (ε : ENNReal).toReal :=
    ENNReal.toReal_pos (ENNReal.coe_pos.mpr hε).ne' hε_top
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (ε : ENNReal).toReal)
  have hm1 : 1 ≤ max m 1 := le_max_right m 1
  have hKdiv : K / ((max m 1 : ℕ) : ℝ) ≤ (ε : ENNReal).toReal := by
    have hm_pos : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hm_pos]
    have hlt : K < (m : ℝ) * (ε : ENNReal).toReal := (div_lt_iff₀ hε_real).mp hm
    have hle : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left m 1)
    nlinarith
  calc
    volume (g '' (critOrder g Ω D ∩ boxAt x₀ r))
        ≤ ENNReal.ofReal (K / ((max m 1 : ℕ) : ℝ)) := hle_m (max m 1) hm1
    _ ≤ ENNReal.ofReal (ε : ENNReal).toReal := ENNReal.ofReal_le_ofReal hKdiv
    _ = (ε : ENNReal) := ENNReal.ofReal_toReal hε_top

private lemma measure_image_null_of_locally_null {D : ℕ} (g : Euc D → ℝ) (S : Set (Euc D))
    (hloc : ∀ x ∈ S, ∃ U ∈ nhds x, volume (g '' (S ∩ U)) = 0) :
    volume (g '' S) = 0 := by
  have hnhds : ∀ x : S, ∃ U : Set (Euc D), x.1 ∈ U ∧ IsOpen U ∧
      volume (g '' (S ∩ U)) = 0 := by
    intro ⟨x, hx⟩
    obtain ⟨V, hV, hvol⟩ := hloc x hx
    obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hxU, hUopen,
      measure_mono_null (image_mono (inter_subset_inter_right S hUV)) hvol⟩
  choose U hxU hUopen hUvol using hnhds
  obtain ⟨T, hTcount, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hsub : g '' S ⊆ ⋃ x : T, g '' (S ∩ U x.1) := by
    rintro _ ⟨y, hyS, rfl⟩
    have hyU : y ∈ ⋃ i : S, U i := mem_iUnion.mpr ⟨⟨y, hyS⟩, hxU ⟨y, hyS⟩⟩
    rw [← hTcov, mem_iUnion₂] at hyU
    rcases hyU with ⟨i, hiT, hyi⟩
    exact mem_iUnion.mpr ⟨⟨i, hiT⟩, ⟨y, ⟨hyS, hyi⟩, rfl⟩⟩
  have : Countable T := hTcount.to_subtype
  exact measure_mono_null hsub (measure_iUnion_null fun ⟨i, _⟩ => hUvol i)

private lemma exists_basis_tuple_ne_zero {D m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc D) ℝ) (hM : M ≠ 0) :
    ∃ idx : Fin m → Fin D, M (fun j => eVec (idx j)) ≠ 0 := by
  by_contra hall
  have hzero : ∀ idx : Fin m → Fin D, M (fun j => eVec (idx j)) = 0 := fun idx =>
    Classical.not_not.mp fun hne => hall ⟨idx, hne⟩
  apply hM
  ext v
  have hv : v = fun j => ∑ i : Fin D, v j i • eVec i := by
    ext j r
    exact congr_arg (fun u : Euc D => u r) (sum_smul_eVec (v j)).symm
  rw [hv, M.map_sum_finset]
  refine Finset.sum_eq_zero fun idx _ => ?_
  have hsmul : M (fun j => v j (idx j) • eVec (idx j)) =
      (∏ j : Fin m, v j (idx j)) * M (fun j => eVec (idx j)) := by
    simpa using M.map_smul_univ (fun j => v j (idx j)) (fun j => eVec (idx j))
  rw [hsmul, hzero idx, mul_zero]

private lemma contDiffOn_eval_iteratedFDeriv {D k : ℕ} {g : Euc D → ℝ}
    {Ω : Set (Euc D)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (idx : Fin k → Fin D) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k g x (fun j => eVec (idx j))) Ω := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euc D) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euc D) ℝ (fun j => eVec (idx j))
  have hit : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k g) Ω := fun y hy =>
    ((hg.contDiffAt (hΩ.mem_nhds hy)).iteratedFDeriv_right
      (m := (∞ : WithTop ℕ∞)) (i := k)
      (by
        change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        rw [← WithTop.coe_add, top_add])).contDiffWithinAt
  exact ev.contDiff.comp_contDiffOn hit

private lemma fderiv_eval_iteratedFDeriv {D k : ℕ} {g : Euc D → ℝ}
    {Ω : Set (Euc D)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) {x : Euc D} (hx : x ∈ Ω)
    (idx : Fin k → Fin D) (i₀ : Fin D) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ k g y (fun j => eVec (idx j))) x (eVec i₀) =
      iteratedFDeriv ℝ (k + 1) g x (Fin.cons (eVec i₀) (fun j => eVec (idx j))) := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euc D) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euc D) ℝ (fun j => eVec (idx j))
  have hcd : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hΩ.mem_nhds hx)
  have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x :=
    (hcd.of_le hle).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  let mvec : Fin (k + 1) → Euc D := Fin.cons (eVec i₀) (fun j => eVec (idx j))
  have hsucc := hdiff.iteratedFDeriv_succ_apply_left' (m := mvec)
  have htail : Fin.tail mvec = fun j => eVec (idx j) := by
    ext j r; simp [mvec, Fin.tail]
  have hzero : mvec 0 = eVec i₀ := rfl
  rw [hzero, htail] at hsucc
  exact hsucc.symm

private lemma morse_sard_real :
    ∀ (D : ℕ) {Ω : Set (Euc D)} {g : Euc D → ℝ},
      IsOpen Ω → ContDiffOn ℝ ∞ g Ω →
      volume (g '' {x : Euc D | x ∈ Ω ∧ fderiv ℝ g x = 0}) = 0
  | 0, Ω, g, _, _ => by
    set S := {x : Euc 0 | x ∈ Ω ∧ fderiv ℝ g x = 0}
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      have hsub : g '' S ⊆ {g x₀} := by
        rintro _ ⟨x, _, rfl⟩
        rw [mem_singleton_iff, Subsingleton.elim x x₀]
      exact measure_mono_null hsub (measure_singleton (g x₀))
    · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, measure_empty]
  | D + 1, Ω, g, hΩ, hg => by
    have hC1 : {x : Euc (D + 1) | x ∈ Ω ∧ fderiv ℝ g x = 0} =
        critOrder g Ω 1 := by
      ext x
      simp only [critOrder, mem_ofPred, and_congr_right_iff]
      intro _
      constructor
      · intro h j hj1 hjle
        have hj : j = 1 := by omega
        subst hj
        rw [← norm_eq_zero, norm_iteratedFDeriv_one, h, norm_zero]
      · intro h
        have h1 := h 1 le_rfl le_rfl
        rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, h1, norm_zero]
    rw [hC1]
    have htop : volume (g '' critOrder g Ω (D + 1)) = 0 :=
      measure_image_null_of_locally_null g (critOrder g Ω (D + 1)) fun x hx =>
        volume_image_critOrder_top_local hΩ hg x hx.1
    have hstratum : ∀ k : ℕ, 1 ≤ k → k ≤ D →
        volume (g '' (critOrder g Ω k \ critOrder g Ω (k + 1))) = 0 := by
      intro k hk1 hkD
      refine measure_image_null_of_locally_null g
        (critOrder g Ω k \ critOrder g Ω (k + 1)) fun x₀ ⟨hx₀k, hx₀nk⟩ => ?_
      have hne : iteratedFDeriv ℝ (k + 1) g x₀ ≠ 0 := by
        intro h0
        apply hx₀nk
        refine ⟨hx₀k.1, fun j hj1 hjle => ?_⟩
        rcases eq_or_lt_of_le hjle with rfl | hjlt
        · exact h0
        · exact hx₀k.2 j hj1 (by omega)
      obtain ⟨idxFull, hidxFull⟩ := exists_basis_tuple_ne_zero _ hne
      set i₀ : Fin (D + 1) := idxFull 0
      let idx : Fin k → Fin (D + 1) := fun j => idxFull j.succ
      have hcons : Fin.cons (eVec i₀) (fun j => eVec (idx j)) =
          fun j => eVec (idxFull j) := by
        ext j r
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro _; rfl
      let w : Euc (D + 1) → ℝ := fun x =>
        iteratedFDeriv ℝ k g x (fun j => eVec (idx j))
      have hw_smooth : ContDiffOn ℝ ∞ w Ω := contDiffOn_eval_iteratedFDeriv hΩ hg idx
      have hw_deriv_ne : fderiv ℝ w x₀ (eVec i₀) ≠ 0 := by
        have heq := fderiv_eval_iteratedFDeriv hΩ hg hx₀k.1 idx i₀
        rw [hcons] at heq
        simpa [w, heq] using hidxFull
      have hw_van : ∀ x ∈ critOrder g Ω k, w x = 0 := fun x hx => by
        simp [w, hx.2 k hk1 le_rfl]
      let h : Euc (D + 1) → Euc (D + 1) := fun x =>
        x + (w x - x i₀) • eVec i₀
      have hh_coord : ∀ x j, h x j = if j = i₀ then w x else x j := by
        intro x j
        simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply]
        split_ifs with hj
        · subst hj; ring
        · ring
      have hh_smooth : ContDiffAt ℝ ∞ h x₀ := by
        have hw_at : ContDiffAt ℝ ∞ w x₀ := hw_smooth.contDiffAt (hΩ.mem_nhds hx₀k.1)
        have hproj : ContDiffAt ℝ ∞ (fun x : Euc (D + 1) => x i₀) x₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.contDiffAt
        exact contDiffAt_id.add ((hw_at.sub hproj).smul contDiffAt_const)
      set dw : Euc (D + 1) →L[ℝ] ℝ := fderiv ℝ w x₀
      let projI0 : Euc (D + 1) →L[ℝ] ℝ := EuclideanSpace.proj i₀
      let A : Euc (D + 1) →L[ℝ] Euc (D + 1) :=
        ContinuousLinearMap.id ℝ (Euc (D + 1)) +
          (dw - projI0).smulRight (eVec i₀)
      have hh_fderiv : HasFDerivAt h A x₀ := by
        have hw_fd : HasFDerivAt w dw x₀ :=
          (hw_smooth.contDiffAt (hΩ.mem_nhds hx₀k.1)).differentiableAt
            (by simp) |>.hasFDerivAt
        have hproj_fd : HasFDerivAt (fun x : Euc (D + 1) => x i₀) projI0 x₀ :=
          projI0.hasFDerivAt
        have hsub_fd : HasFDerivAt (fun x => w x - x i₀) (dw - projI0) x₀ :=
          hw_fd.sub hproj_fd
        exact (hasFDerivAt_id x₀).add (hsub_fd.smul_const (eVec i₀))
      have hA_inj : Function.Injective A := by
        intro v₁ v₂ hv12
        set v : Euc (D + 1) := v₁ - v₂
        have hv0 : A v = 0 := by simp [v, map_sub, hv12]
        suffices hv_zero : v = 0 from sub_eq_zero.mp hv_zero
        have hcoord : ∀ j ≠ i₀, v j = 0 := by
          intro j hj
          have h1 := congr_arg (fun u : Euc (D + 1) => u j) hv0
          simpa [A, projI0, eVec_apply, hj] using h1
        have hveq : v = v i₀ • eVec i₀ := by
          ext j
          rw [PiLp.smul_apply, smul_eq_mul, eVec_apply]
          split_ifs with hj
          · subst hj; ring
          · rw [mul_zero]; exact hcoord j hj
        have hi0 := congr_arg (fun u : Euc (D + 1) => u i₀) hv0
        have hi0_val : (A v) i₀ = v i₀ + (dw v - v i₀) := by
          simp [A, projI0, eVec_apply]
        rw [hv0] at hi0_val
        have hdw0 : dw v = 0 := by
          have hz : (0 : Euc (D + 1)) i₀ = 0 := rfl
          linarith
        let _ := hi0
        rw [hveq, map_smul, smul_eq_mul] at hdw0
        have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hdw0).resolve_right hw_deriv_ne
        rw [hveq, hvi0, zero_smul]
      let Aeq : Euc (D + 1) ≃L[ℝ] Euc (D + 1) :=
        LinearEquiv.toContinuousLinearEquiv
          (LinearEquiv.ofBijective A.toLinearMap
            ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩)
      have hh_fderiv' : HasFDerivAt h (Aeq : Euc (D + 1) →L[ℝ] Euc (D + 1)) x₀ :=
        hh_fderiv
      let φ := hh_smooth.toOpenPartialHomeomorph h hh_fderiv' (by simp)
      have hx₀_src : x₀ ∈ φ.source :=
        hh_smooth.mem_toOpenPartialHomeomorph_source hh_fderiv' (by simp)
      have hh_cle : ∀ x ∈ Ω, fderiv ℝ w x (eVec i₀) ≠ 0 →
          ∃ Ax : Euc (D + 1) ≃L[ℝ] Euc (D + 1),
            HasFDerivAt h (Ax : Euc (D + 1) →L[ℝ] Euc (D + 1)) x := by
        intro x hxΩ hnz
        let dwx : Euc (D + 1) →L[ℝ] ℝ := fderiv ℝ w x
        let Ax : Euc (D + 1) →L[ℝ] Euc (D + 1) :=
          ContinuousLinearMap.id ℝ (Euc (D + 1)) +
            (dwx - projI0).smulRight (eVec i₀)
        have hfd : HasFDerivAt h Ax x := by
          have hw_fdx : HasFDerivAt w dwx x :=
            ((hw_smooth.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by simp)).hasFDerivAt
          exact (hasFDerivAt_id x).add ((hw_fdx.sub projI0.hasFDerivAt).smul_const (eVec i₀))
        have hinj : Function.Injective Ax := by
          intro v₁ v₂ hv12
          set v : Euc (D + 1) := v₁ - v₂
          have hv0 : Ax v = 0 := by simp [v, map_sub, hv12]
          suffices hv_zero : v = 0 from sub_eq_zero.mp hv_zero
          have hcoord : ∀ j ≠ i₀, v j = 0 := fun j hj => by
            simpa [Ax, projI0, eVec_apply, hj] using
              congr_arg (fun u : Euc (D + 1) => u j) hv0
          have hveq : v = v i₀ • eVec i₀ := by
            ext j
            rw [PiLp.smul_apply, smul_eq_mul, eVec_apply]
            split_ifs with hj
            · subst hj; ring
            · rw [mul_zero]; exact hcoord j hj
          have hi0 : v i₀ * dwx (eVec i₀) = 0 := by
            have h1 := congr_arg (fun u : Euc (D + 1) => u i₀) hv0
            have h1' : v i₀ + (dwx v - v i₀) = 0 := by
              simpa [Ax, projI0, eVec_apply] using h1
            have h2 : dwx v = v i₀ * dwx (eVec i₀) := by
              conv_lhs => rw [hveq]
              rw [map_smul, smul_eq_mul]
            linarith
          have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hi0).resolve_right hnz
          rw [hveq, hvi0, zero_smul]
        let Aeq : Euc (D + 1) ≃ₗ[ℝ] Euc (D + 1) :=
          LinearEquiv.ofBijective Ax.toLinearMap
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        exact ⟨Aeq.toContinuousLinearEquiv, hfd⟩
      have hψ_ev : ∀ᶠ y in nhds (h x₀), ContDiffAt ℝ ∞ φ.symm y := by
        have hsymm_x0 : φ.symm (h x₀) = x₀ := φ.left_inv hx₀_src
        have hcont_symm : ContinuousAt φ.symm (h x₀) :=
          φ.continuousAt_symm
            (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
        have hdw_cont : ContinuousOn (fun x => fderiv ℝ w x (eVec i₀)) Ω := by
          have hc : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (eVec i₀)) Ω := fun x hx => by
            have h1 : ContDiffAt ℝ ∞ (fderiv ℝ w) x :=
              (hw_smooth.contDiffAt (hΩ.mem_nhds hx)).fderiv_right
                (m := (∞ : WithTop ℕ∞))
                (by
                  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤
                    ((⊤ : ℕ∞) : WithTop ℕ∞)
                  rw [← WithTop.coe_add, top_add])
            exact ((ContinuousLinearMap.apply ℝ ℝ (eVec i₀)).contDiff.contDiffAt.comp
              x h1).contDiffWithinAt
          exact hc.continuousOn
        have hreg_nhds : {x : Euc (D + 1) | x ∈ Ω ∧ fderiv ℝ w x (eVec i₀) ≠ 0} ∈ nhds x₀ := by
          have h1 : ∀ᶠ x in nhdsWithin x₀ Ω, fderiv ℝ w x (eVec i₀) ≠ 0 :=
            (hdw_cont x₀ hx₀k.1).eventually_ne hw_deriv_ne
          rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀k.1)] at h1
          exact Filter.inter_mem (hΩ.mem_nhds hx₀k.1) h1
        have htgt : φ.target ∈ nhds (h x₀) :=
          φ.open_target.mem_nhds
            (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
        have hpre : φ.symm ⁻¹' {x | x ∈ Ω ∧ fderiv ℝ w x (eVec i₀) ≠ 0} ∈ nhds (h x₀) :=
          hcont_symm.preimage_mem_nhds (by rwa [hsymm_x0])
        filter_upwards [htgt, hpre] with y hy_tgt ⟨hy_Ω, hy_nz⟩
        obtain ⟨Ax, hAx⟩ := hh_cle (φ.symm y) hy_Ω hy_nz
        have hh_at : ContDiffAt ℝ ∞ h (φ.symm y) := by
          have hwy : ContDiffAt ℝ ∞ w (φ.symm y) := hw_smooth.contDiffAt (hΩ.mem_nhds hy_Ω)
          exact contDiffAt_id.add ((hwy.sub projI0.contDiff.contDiffAt).smul contDiffAt_const)
        exact φ.contDiffAt_symm hy_tgt hAx hh_at
      have htgt_nhds : φ.target ∈ nhds (h x₀) :=
        φ.open_target.mem_nhds
          (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
      have hpre_nhds : φ.symm ⁻¹' Ω ∈ nhds (h x₀) := by
        have hsymm_x0 : φ.symm (h x₀) = x₀ := φ.left_inv hx₀_src
        have hcont_symm : ContinuousAt φ.symm (h x₀) :=
          φ.continuousAt_symm
            (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
        refine hcont_symm.preimage_mem_nhds ?_
        rw [hsymm_x0]
        exact hΩ.mem_nhds hx₀k.1
      obtain ⟨W, hWsub, hWopen, hhx₀W⟩ := mem_nhds_iff.mp
        (Filter.inter_mem (Filter.inter_mem htgt_nhds hpre_nhds) hψ_ev)
      set U : Set (Euc (D + 1)) := (φ.source ∩ Ω) ∩ h ⁻¹' W
      have hU_nhds : U ∈ nhds x₀ := by
        refine Filter.inter_mem
          ((φ.open_source.inter hΩ).mem_nhds ⟨hx₀_src, hx₀k.1⟩) ?_
        exact hh_smooth.continuousAt.preimage_mem_nhds (hWopen.mem_nhds hhx₀W)
      let emb : Euc D →L[ℝ] Euc (D + 1) :=
        ∑ j : Fin D, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (eVec (i₀.succAbove j))
      have hemb_sum : ∀ y : Euc D,
          emb y = ∑ l : Fin D, y l • eVec (i₀.succAbove l) := fun y => by
        simp only [emb, sum_apply, ContinuousLinearMap.smulRight_apply]
        rfl
      have hemb_apply : ∀ (y : Euc D) (j : Fin D), emb y (i₀.succAbove j) = y j := by
        intro y j
        rw [hemb_sum, euc_sum_apply]
        simp [eVec_apply, Fin.succAbove_right_injective.eq_iff]
      have hemb_i0 : ∀ y : Euc D, emb y i₀ = 0 := by
        intro y
        rw [hemb_sum, euc_sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [PiLp.smul_apply, smul_eq_mul, eVec_apply,
          if_neg (Fin.succAbove_ne i₀ l).symm, mul_zero]
      set Ω' : Set (Euc D) := emb ⁻¹' W
      have hΩ' : IsOpen Ω' := hWopen.preimage emb.continuous
      let g' : Euc D → ℝ := fun y => g (φ.symm (emb y))
      have hψ_smooth : ContDiffOn ℝ ∞ φ.symm W := fun y hy => by
        have hc : ContDiffAt ℝ ∞ φ.symm y := (hWsub hy).2
        exact hc.contDiffWithinAt
      have hψ_maps : MapsTo φ.symm W Ω := fun y hy => (hWsub hy).1.2
      have hg'_smooth : ContDiffOn ℝ ∞ g' Ω' :=
        hg.comp (hψ_smooth.comp emb.contDiff.contDiffOn (fun _ hy => hy))
          (fun _ hy => hψ_maps hy)
      have hsub_img : g '' ((critOrder g Ω k \ critOrder g Ω (k + 1)) ∩ U) ⊆
          g' '' {y : Euc D | y ∈ Ω' ∧ fderiv ℝ g' y = 0} := by
        rintro _ ⟨x, ⟨⟨hxk, _⟩, ⟨hx_src, _⟩, hxhW⟩, rfl⟩
        let y : Euc D := (WithLp.equiv 2 (Fin D → ℝ)).symm
          (fun j => h x (i₀.succAbove j))
        have hemb_y : emb y = h x := by
          ext r
          by_cases hr : r = i₀
          · rw [hr, hemb_i0, hh_coord, if_pos rfl, hw_van x hxk]
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hr
            rw [← hj, hemb_apply]
            rfl
        have hyΩ' : y ∈ Ω' := by
          change emb y ∈ W
          rw [hemb_y]
          exact hxhW
        have hsymm_y : φ.symm (emb y) = x := by
          rw [hemb_y]
          exact φ.left_inv hx_src
        have hgx0 : fderiv ℝ g x = 0 := by
          have h1 := hxk.2 1 le_rfl hk1
          rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, h1, norm_zero]
        have hfd_g' : fderiv ℝ g' y = 0 := by
          have hφ_diff : DifferentiableAt ℝ φ.symm (emb y) := by
            rw [hemb_y]
            have hc : ContDiffAt ℝ ∞ φ.symm (h x) := (hWsub hxhW).2
            exact hc.differentiableAt (by simp)
          have hd_in : DifferentiableAt ℝ (φ.symm ∘ emb) y :=
            DifferentiableAt.comp y hφ_diff emb.differentiableAt
          have hd_g : DifferentiableAt ℝ g (φ.symm (emb y)) := by
            rw [hsymm_y]
            exact (hg.contDiffAt (hΩ.mem_nhds hxk.1)).differentiableAt (by simp)
          change fderiv ℝ (g ∘ (φ.symm ∘ emb)) y = 0
          rw [fderiv_comp y hd_g hd_in]
          change (fderiv ℝ g (φ.symm (emb y))).comp (fderiv ℝ (φ.symm ∘ emb) y) = 0
          rw [hsymm_y, hgx0, ContinuousLinearMap.zero_comp]
        exact ⟨y, ⟨hyΩ', hfd_g'⟩, by simp [g', hsymm_y]⟩
      exact ⟨U, hU_nhds,
        measure_mono_null hsub_img (morse_sard_real D hΩ' hg'_smooth)⟩
    have hdecomp : critOrder g Ω 1 ⊆
        critOrder g Ω (D + 1) ∪
          ⋃ k ∈ Finset.Icc 1 D, (critOrder g Ω k \ critOrder g Ω (k + 1)) := by
      intro x hx
      by_cases htop_x : x ∈ critOrder g Ω (D + 1)
      · exact Or.inl htop_x
      · right
        have hex : ∃ m : ℕ, m ≤ D ∧ x ∉ critOrder g Ω (m + 1) := ⟨D, le_rfl, htop_x⟩
        classical
        set m := Nat.find hex
        have hm_spec : m ≤ D ∧ x ∉ critOrder g Ω (m + 1) := Nat.find_spec hex
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hz : m = 0 := by omega
          have hspec0 : x ∉ critOrder g Ω (0 + 1) := hz ▸ hm_spec.2
          exact hspec0 hx
        have hxm : x ∈ critOrder g Ω m := by
          rcases eq_or_lt_of_le hm1 with heqm | hgt
          · exact heqm ▸ hx
          · have hprev := Nat.find_min hex (m := m - 1) (by omega)
            have hsub : m - 1 + 1 = m := by omega
            by_contra hnot
            exact hprev ⟨by omega, by rwa [hsub]⟩
        exact mem_biUnion (Finset.mem_Icc.mpr ⟨hm1, hm_spec.1⟩) ⟨hxm, hm_spec.2⟩
    have himg : g '' critOrder g Ω 1 ⊆
        g '' critOrder g Ω (D + 1) ∪
          ⋃ k ∈ Finset.Icc 1 D, g '' (critOrder g Ω k \ critOrder g Ω (k + 1)) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hdecomp hx with h1 | h2
      · exact Or.inl ⟨x, h1, rfl⟩
      · right
        rw [mem_iUnion₂] at h2
        rcases h2 with ⟨k, hk, hxk⟩
        exact mem_biUnion hk ⟨x, hxk, rfl⟩
    refine measure_mono_null himg (measure_union_null htop ?_)
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk =>
      hstratum k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-! ### Section 2. Smooth Gram-Schmidt orthonormalization on frames -/

private noncomputable def frameEquiv (n N : ℕ) :
    (Fin n → Euc N) ≃L[ℝ] Euc (n * N) := by
  let eLin : (Fin n → Euc N) ≃ₗ[ℝ] Euc (n * N) :=
    { toFun := fun L => (WithLp.equiv 2 (Fin (n * N) → ℝ)).symm
        (fun p => L (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl
      invFun := fun z i => (WithLp.equiv 2 (Fin N → ℝ)).symm
        (fun k => z (finProdFinEquiv (i, k)))
      left_inv := fun L => by
        ext i k
        change L (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2 = L i k
        rw [finProdFinEquiv.symm_apply_apply]
      right_inv := fun z => by
        ext p
        change z (finProdFinEquiv (finProdFinEquiv.symm p)) = z p
        rw [finProdFinEquiv.apply_symm_apply] }
  exact eLin.toContinuousLinearEquiv

private noncomputable def gsRaw {n N : ℕ} (L : Fin n → Euc N) : Fin n → Euc N
  | ⟨i, hi⟩ =>
    let w : Euc N := L ⟨i, hi⟩ -
      ∑ j : Fin i,
        @inner ℝ (Euc N) _ (L ⟨i, hi⟩) (gsRaw L ⟨j.1, lt_trans j.2 hi⟩) •
          gsRaw L ⟨j.1, lt_trans j.2 hi⟩
    (‖w‖⁻¹) • w
termination_by i => i.1

private noncomputable def gsStep {n N : ℕ} (L : Fin n → Euc N) (i : Fin n) : Euc N :=
  L i - ∑ j : Fin i.1,
    @inner ℝ (Euc N) _ (L i) (gsRaw L ⟨j.1, lt_trans j.2 i.2⟩) •
      gsRaw L ⟨j.1, lt_trans j.2 i.2⟩

private lemma gsRaw_eq {n N : ℕ} (L : Fin n → Euc N) (i : Fin n) :
    gsRaw L i = (‖gsStep L i‖⁻¹) • gsStep L i := by
  rcases i with ⟨i, hi⟩
  rw [gsRaw]
  rfl

private lemma gsRaw_mem_span {n N : ℕ} (L : Fin n → Euc N) :
    ∀ (m : ℕ) (hm : m < n),
      gsRaw L ⟨m, hm⟩ ∈
        Submodule.span ℝ (L '' (Finset.univ.filter fun k : Fin n => k.1 ≤ m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rw [gsRaw_eq]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · refine Submodule.subset_span ⟨⟨m, hm⟩, ?_, rfl⟩
      simp
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.span_mono (image_mono fun k hk => ?_)
        (ih j.1 j.2 (lt_trans j.2 hm))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact le_trans hk j.2.le

private lemma gsStep_ne_zero {n N : ℕ} {L : Fin n → Euc N}
    (hL : LinearIndependent ℝ L) (i : Fin n) :
    gsStep L i ≠ 0 := by
  intro h0
  have hmem : L i ∈ Submodule.span ℝ (L '' ({i}ᶜ : Set (Fin n))) := by
    have heq : L i = ∑ j : Fin i.1,
        @inner ℝ (Euc N) _ (L i) (gsRaw L ⟨j.1, lt_trans j.2 i.2⟩) •
          gsRaw L ⟨j.1, lt_trans j.2 i.2⟩ := sub_eq_zero.mp h0
    rw [heq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.span_mono (image_mono fun k hk => ?_)
      (gsRaw_mem_span L j.1 (lt_trans j.2 i.2))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    change k ≠ i
    intro hki
    subst hki
    exact lt_irrefl k.1 (lt_of_le_of_lt hk j.2)
  exact (linearIndependent_iff_notMem_span.mp hL i)
    (Submodule.span_mono (fun v hv => by
      rcases hv with ⟨k, hk, rfl⟩
      exact ⟨k, ⟨Set.mem_univ k, hk⟩, rfl⟩) hmem)

private lemma gsRaw_orthonormal {n N : ℕ} {L : Fin n → Euc N}
    (hL : LinearIndependent ℝ L) (i j : Fin n) :
    @inner ℝ (Euc N) _ (gsRaw L i) (gsRaw L j) = if i = j then (1 : ℝ) else 0 := by
  have horth : ∀ (a : ℕ) (ha : a < n),
      (‖gsRaw L ⟨a, ha⟩‖ = 1) ∧
      ∀ (b : ℕ) (hb : b < a),
        @inner ℝ (Euc N) _ (gsRaw L ⟨a, ha⟩) (gsRaw L ⟨b, lt_trans hb ha⟩) = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      have hne : gsStep L ⟨a, ha⟩ ≠ 0 := gsStep_ne_zero hL ⟨a, ha⟩
      have hnorm : ‖gsRaw L ⟨a, ha⟩‖ = 1 := by
        rw [gsRaw_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      refine ⟨hnorm, fun b hb => ?_⟩
      have hw_orth : @inner ℝ (Euc N) _ (gsStep L ⟨a, ha⟩)
          (gsRaw L ⟨b, lt_trans hb ha⟩) = 0 := by
        simp only [gsStep, inner_sub_left, sum_inner]
        have hsum : ∑ c : Fin a,
            @inner ℝ (Euc N) _
              (@inner ℝ (Euc N) _ (L ⟨a, ha⟩) (gsRaw L ⟨c.1, lt_trans c.2 ha⟩) •
                gsRaw L ⟨c.1, lt_trans c.2 ha⟩)
              (gsRaw L ⟨b, lt_trans hb ha⟩) =
            @inner ℝ (Euc N) _ (L ⟨a, ha⟩) (gsRaw L ⟨b, lt_trans hb ha⟩) := by
          rw [Finset.sum_eq_single ⟨b, hb⟩]
          · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              (ih b hb (lt_trans hb ha)).1, one_pow, mul_one]
          · intro c _ hcb
            rw [inner_smul_left, RCLike.conj_to_real]
            have hne_val : c.1 ≠ b := fun he => hcb (Fin.ext he)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · rw [real_inner_comm (gsRaw L ⟨b, lt_trans hb ha⟩) (gsRaw L ⟨c.1, lt_trans c.2 ha⟩),
                (ih b hb (lt_trans hb ha)).2 c.1 hlt, mul_zero]
            · rw [(ih c.1 c.2 (lt_trans c.2 ha)).2 b hgt, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum, sub_self]
      rw [gsRaw_eq, inner_smul_left, RCLike.conj_to_real, hw_orth, mul_zero]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hij : i ≠ j := fun h => by subst h; exact lt_irrefl i.1 hlt
    rw [if_neg hij, real_inner_comm]
    exact (horth j.1 j.2).2 i.1 hlt
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [if_pos rfl, real_inner_self_eq_norm_sq, (horth i.1 i.2).1, one_pow]
  · have hij : i ≠ j := fun h => by subst h; exact lt_irrefl i.1 hgt
    rw [if_neg hij]
    exact (horth i.1 i.2).2 j.1 hgt

private lemma gsRaw_eq_self_of_orthonormal {n N : ℕ} {L : Fin n → Euc N}
    (horth : Orthonormal ℝ L) (i : Fin n) :
    gsRaw L i = L i := by
  rcases i with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hstep : gsStep L ⟨m, hm⟩ = L ⟨m, hm⟩ := by
      simp only [gsStep, sub_eq_self]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ih j.1 j.2 (lt_trans j.2 hm)]
      have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨j.1, lt_trans j.2 hm⟩ := fun h =>
        (lt_irrefl j.1) (congr_arg Fin.val h ▸ j.2)
      rw [horth.2 hne, zero_smul]
    rw [gsRaw_eq, hstep, horth.1 ⟨m, hm⟩, inv_one, one_smul]

private lemma contDiffOn_inv_norm {N : ℕ} :
    ContDiffOn ℝ ∞ (fun w : Euc N => ‖w‖⁻¹) {w : Euc N | w ≠ 0} := by
  intro w hw
  have hw0 : w ≠ 0 := hw
  have hsq_pos : 0 < @inner ℝ (Euc N) _ w w := real_inner_self_pos.mpr hw0
  have hinner : ContDiffAt ℝ ∞ (fun v : Euc N => @inner ℝ (Euc N) _ v v) w :=
    contDiffAt_id.inner ℝ contDiffAt_id
  have hsqrt : ContDiffAt ℝ ∞ (fun v : Euc N => Real.sqrt (@inner ℝ (Euc N) _ v v)) w :=
    hinner.sqrt hsq_pos.ne'
  have hinv : ContDiffAt ℝ ∞
      (fun v : Euc N => (Real.sqrt (@inner ℝ (Euc N) _ v v))⁻¹) w :=
    hsqrt.inv (Real.sqrt_pos.mpr hsq_pos).ne'
  have heq : (fun v : Euc N => ‖v‖⁻¹) =
      fun v : Euc N => (Real.sqrt (@inner ℝ (Euc N) _ v v))⁻¹ := by
    ext v
    rw [norm_eq_sqrt_real_inner]
  rw [heq]
  exact hinv.contDiffWithinAt

private def indepFrames (n N : ℕ) : Set (Fin n → Euc N) :=
  {L : Fin n → Euc N | LinearIndependent ℝ L}

private lemma isOpen_indepFrames (n N : ℕ) : IsOpen (indepFrames n N) :=
  isOpen_setOfPred_linearIndependent

private lemma contDiffOn_gsRaw {n N : ℕ} (i : Fin n) :
    ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => gsRaw L i) (indepFrames n N) := by
  rcases i with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hLi : ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => L ⟨m, hm⟩) (indepFrames n N) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Euc N)
        (⟨m, hm⟩ : Fin n)).contDiff.contDiffOn
    have hsum : ContDiffOn ℝ ∞
        (fun L : Fin n → Euc N => ∑ j ∈ (Finset.univ : Finset (Fin m)),
          @inner ℝ (Euc N) _ (L ⟨m, hm⟩) (gsRaw L ⟨j.1, lt_trans j.2 hm⟩) •
            gsRaw L ⟨j.1, lt_trans j.2 hm⟩)
        (indepFrames n N) :=
      ContDiffOn.sum fun j _ =>
        ((hLi.inner ℝ (ih j.1 j.2 (lt_trans j.2 hm))).smul
          (ih j.1 j.2 (lt_trans j.2 hm)))
    have hstep : ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => gsStep L ⟨m, hm⟩)
        (indepFrames n N) := hLi.sub hsum
    have hinv : ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => ‖gsStep L ⟨m, hm⟩‖⁻¹)
        (indepFrames n N) :=
      contDiffOn_inv_norm.comp hstep (fun _ hL => gsStep_ne_zero hL ⟨m, hm⟩)
    have heq : (fun L : Fin n → Euc N => gsRaw L ⟨m, hm⟩) =
        fun L => ‖gsStep L ⟨m, hm⟩‖⁻¹ • gsStep L ⟨m, hm⟩ := by
      ext L r
      rw [gsRaw_eq]
    rw [heq]
    exact hinv.smul hstep

private lemma gsRaw_fderiv_skew {n N : ℕ} {L₀ : Fin n → Euc N}
    (horth : Orthonormal ℝ L₀) (H : Fin n → Euc N) (i j : Fin n) :
    @inner ℝ (Euc N) _ (fderiv ℝ (fun L => gsRaw L i) L₀ H) (L₀ j) +
      @inner ℝ (Euc N) _ (L₀ i) (fderiv ℝ (fun L => gsRaw L j) L₀ H) = 0 := by
  have hL₀ : L₀ ∈ indepFrames n N := horth.linearIndependent
  have hnhds : indepFrames n N ∈ nhds L₀ := (isOpen_indepFrames n N).mem_nhds hL₀
  have hdi : HasDerivAt (fun t : ℝ => gsRaw (L₀ + t • H) i)
      (fderiv ℝ (fun L => gsRaw L i) L₀ H) 0 := by
    have hL : HasDerivAt (fun t : ℝ => L₀ + t • H) H 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add L₀
      simpa using h1
    have hg : HasFDerivAt (fun L => gsRaw L i) (fderiv ℝ (fun L => gsRaw L i) L₀)
        (L₀ + (0 : ℝ) • H) := by
      rw [zero_smul, add_zero]
      exact ((contDiffOn_gsRaw i).contDiffAt hnhds).differentiableAt (by simp) |>.hasFDerivAt
    exact hg.comp_hasDerivAt 0 hL
  have hdj : HasDerivAt (fun t : ℝ => gsRaw (L₀ + t • H) j)
      (fderiv ℝ (fun L => gsRaw L j) L₀ H) 0 := by
    have hL : HasDerivAt (fun t : ℝ => L₀ + t • H) H 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add L₀
      simpa using h1
    have hg : HasFDerivAt (fun L => gsRaw L j) (fderiv ℝ (fun L => gsRaw L j) L₀)
        (L₀ + (0 : ℝ) • H) := by
      rw [zero_smul, add_zero]
      exact ((contDiffOn_gsRaw j).contDiffAt hnhds).differentiableAt (by simp) |>.hasFDerivAt
    exact hg.comp_hasDerivAt 0 hL
  have hinner_d := hdi.inner ℝ hdj
  have hL_cont : ContinuousAt (fun t : ℝ => L₀ + t • H) 0 := by fun_prop
  have ht_nhds : (fun t : ℝ => L₀ + t • H) ⁻¹' indepFrames n N ∈ nhds (0 : ℝ) :=
    hL_cont.preimage_mem_nhds (by simpa using hnhds)
  have hconst : (fun t : ℝ => @inner ℝ (Euc N) _
      (gsRaw (L₀ + t • H) i) (gsRaw (L₀ + t • H) j)) =ᶠ[nhds (0 : ℝ)]
      fun _ => if i = j then (1 : ℝ) else 0 :=
    Filter.eventually_of_mem ht_nhds fun t ht => gsRaw_orthonormal ht i j
  have hzero_d : HasDerivAt (fun t : ℝ => @inner ℝ (Euc N) _
      (gsRaw (L₀ + t • H) i) (gsRaw (L₀ + t • H) j)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℝ) else 0)).congr_of_eventuallyEq hconst
  have heq := hinner_d.unique hzero_d
  simp only [zero_smul, add_zero, gsRaw_eq_self_of_orthonormal horth] at heq
  linarith [real_inner_comm (fderiv ℝ (fun L => gsRaw L i) L₀ H) (L₀ j)]

/-! ### Section 3. Homogeneous cubics, polarization, and apolar orthogonality on `ℝ⁶` -/

private noncomputable def evalEuc {k : ℕ} (f : MvPolynomial (Fin k) ℝ) (x : Euc k) : ℝ :=
  MvPolynomial.eval (fun i => x i) f

private lemma evalEuc_smul {d k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : f.IsHomogeneous d) (c : ℝ) (x : Euc k) :
    evalEuc f (c • x) = c ^ d * evalEuc f x := by
  classical
  simp only [evalEuc, MvPolynomial.eval_eq, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have hw : s.weight (fun _ => (1 : ℕ)) = d := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  have hprod : ∏ i ∈ s.support, (c * x i) ^ s i =
      c ^ d * ∏ i ∈ s.support, x i ^ s i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

private lemma contDiff_evalEuc {k : ℕ} (f : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ ∞ (evalEuc f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have heq : evalEuc (MvPolynomial.C a : MvPolynomial (Fin k) ℝ) = fun _ => a := by
      ext x; simp [evalEuc]
    rw [heq]
    exact contDiff_const
  | add p q hp hq =>
    have heq : evalEuc (p + q) = fun x => evalEuc p x + evalEuc q x := by
      ext x; simp [evalEuc]
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    have heq : evalEuc (p * MvPolynomial.X i) = fun x => evalEuc p x * x i := by
      ext x; simp [evalEuc]
    rw [heq]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma prod_pow_of_sum_eq {k : ℕ} :
    ∀ (m : ℕ) (s : Fin k →₀ ℕ), (∑ r : Fin k, s r = m) →
      ∃ idx : Fin m → Fin k, ∀ x : Euc k,
        ∏ r : Fin k, x r ^ s r = ∏ a : Fin m, x (idx a)
  | 0, s, hs => by
    have hz : ∀ r : Fin k, s r = 0 := fun r =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ r)).trans hs.le)
    exact ⟨Fin.elim0, fun x => by simp [hz]⟩
  | m + 1, s, hs => by
    have hex : ∃ i₀ : Fin k, 0 < s i₀ := by
      by_contra hall
      have hz : ∀ r : Fin k, s r = 0 := fun r => by
        have := not_lt.mp fun h => hall ⟨r, h⟩; omega
      simp [hz] at hs
    rcases hex with ⟨i₀, hi₀⟩
    classical
    let s' : Fin k →₀ ℕ := s - Finsupp.single i₀ 1
    have hs'_app : ∀ r : Fin k, s' r = if r = i₀ then s i₀ - 1 else s r := by
      intro r
      simp only [s', Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hr : r = i₀
      · simp [hr]
      · have hne : i₀ ≠ r := Ne.symm hr
        simp [hr, hne]
    have hs'_sum : ∑ r : Fin k, s' r = m := by
      have hadd : (∑ r : Fin k, s' r) + 1 = ∑ r : Fin k, s r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ r ∈ Finset.univ.erase i₀, s' r =
            ∑ r ∈ Finset.univ.erase i₀, s r :=
          Finset.sum_congr rfl fun r hr => by
            rw [hs'_app, if_neg (Finset.ne_of_mem_erase hr)]
        rw [hrest, hs'_app, if_pos rfl]
        omega
      omega
    obtain ⟨idx', hidx'⟩ := prod_pow_of_sum_eq m s' hs'_sum
    refine ⟨Fin.cons i₀ idx', fun x => ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hidx' x]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∏ r ∈ Finset.univ.erase i₀, x r ^ s' r =
        ∏ r ∈ Finset.univ.erase i₀, x r ^ s r :=
      Finset.prod_congr rfl fun r hr => by
        rw [hs'_app, if_neg (Finset.ne_of_mem_erase hr)]
    rw [hrest, hs'_app, if_pos rfl]
    have hpow : x i₀ ^ s i₀ = x i₀ * x i₀ ^ (s i₀ - 1) := by
      have h1 : s i₀ = (s i₀ - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    rw [hpow, mul_assoc]

private lemma isCubicForm_of_homog3 {k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : f.IsHomogeneous 3) :
    ∃ c : Fin k → Fin k → Fin k → ℝ,
      ∀ x : Euc k, evalEuc f x =
        ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, c i j l * x i * x j * x l := by
  classical
  have hdecomp : ∀ x : Euc k, evalEuc f x =
      ∑ s ∈ f.support, MvPolynomial.coeff s f * ∏ i : Fin k, x i ^ s i := fun x => by
    rw [evalEuc, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s _ => congr_arg _ ?_
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hmon : ∀ s ∈ f.support, ∃ i j l : Fin k,
      ∀ x : Euc k, ∏ r : Fin k, x r ^ s r = x i * x j * x l := by
    intro s hs
    have hdeg : s.weight (fun _ => (1 : ℕ)) = 3 :=
      hf (MvPolynomial.mem_support_iff.mp hs)
    have hsum : ∑ r : Fin k, s r = 3 := by
      have hw : ∑ r ∈ s.support, s r = 3 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
      rw [← hw]
      exact (Finset.sum_subset (Finset.subset_univ s.support)
        fun r _ hr => Finsupp.notMem_support_iff.mp hr).symm
    obtain ⟨idx, hidx⟩ := prod_pow_of_sum_eq 3 s hsum
    exact ⟨idx 0, idx 1, idx 2, fun x => by
      rw [hidx x, Fin.prod_univ_three]⟩
  choose fi fj fl hfl using hmon
  refine ⟨fun i j l => ∑ s ∈ f.support.attach,
      if fi s.1 s.2 = i ∧ fj s.1 s.2 = j ∧ fl s.1 s.2 = l then
        MvPolynomial.coeff s.1 f
      else 0, fun x => ?_⟩
  rw [hdecomp x, ← Finset.sum_attach f.support]
  calc
    ∑ s ∈ f.support.attach, MvPolynomial.coeff s.1 f * ∏ r : Fin k, x r ^ s.1 r
        = ∑ s ∈ f.support.attach,
            MvPolynomial.coeff s.1 f *
              (x (fi s.1 s.2) * x (fj s.1 s.2) * x (fl s.1 s.2)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hfl s.1 s.2 x]
    _ = ∑ s ∈ f.support.attach, ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          (if fi s.1 s.2 = i ∧ fj s.1 s.2 = j ∧ fl s.1 s.2 = l then
            MvPolynomial.coeff s.1 f else 0) * x i * x j * x l := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have h1 : ∀ a b d : Fin k,
              (if fi s.1 s.2 = a ∧ fj s.1 s.2 = b ∧ fl s.1 s.2 = d then
                MvPolynomial.coeff s.1 f else 0) * x a * x b * x d =
              if fi s.1 s.2 = a then
                (if fj s.1 s.2 = b then
                  (if fl s.1 s.2 = d then
                    MvPolynomial.coeff s.1 f * (x a * x b * x d) else 0) else 0) else 0 := by
            intro a b d
            by_cases ha : fi s.1 s.2 = a <;> by_cases hb : fj s.1 s.2 = b <;>
              by_cases hd : fl s.1 s.2 = d <;> simp [ha, hb, hd, mul_assoc]
          simp_rw [h1]
          simp [mul_assoc]
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          (∑ s ∈ f.support.attach,
            if fi s.1 s.2 = i ∧ fj s.1 s.2 = j ∧ fl s.1 s.2 = l then
              MvPolynomial.coeff s.1 f else 0) * x i * x j * x l := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]

private def IsCubicFn {k : ℕ} (p : Euc k → ℝ) : Prop :=
  ∃ c : Fin k → Fin k → Fin k → ℝ,
    ∀ x : Euc k, p x = ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, c i j l * x i * x j * x l

private lemma isCubicFn_evalEuc {k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : f.IsHomogeneous 3) : IsCubicFn (evalEuc f) :=
  isCubicForm_of_homog3 hf

private noncomputable def polar3 (p : Euc 6 → ℝ) (u v w : Euc 6) : ℝ :=
  p (u + v + w) - p (u + v) - p (u + w) - p (v + w) + p u + p v + p w - p 0

private lemma polar3_monomial (i j l : Fin 6) (u v w : Euc 6) :
    polar3 (fun x : Euc 6 => x i * x j * x l) u v w =
      u i * v j * w l + u i * w j * v l + v i * u j * w l +
      v i * w j * u l + w i * u j * v l + w i * v j * u l := by
  simp only [polar3, PiLp.add_apply, PiLp.zero_apply]
  ring

private lemma polar3_sym_tensor {p : Euc 6 → ℝ} (hp : IsCubicFn p) :
    ∃ T : Fin 6 → Fin 6 → Fin 6 → ℝ,
      ∀ u v w : Euc 6,
        polar3 p u v w = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
          T i j l * u i * v j * w l := by
  rcases hp with ⟨c, hc⟩
  refine ⟨fun i j l => c i j l + c i l j + c j i l + c j l i + c l i j + c l j i,
    fun u v w => ?_⟩
  have hexp : polar3 p u v w =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        c i j l * polar3 (fun x : Euc 6 => x i * x j * x l) u v w := by
    simp only [polar3, hc]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [hexp]
  simp only [polar3_monomial, add_mul, mul_add]
  simp only [Finset.sum_add_distrib]
  have s2 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (u i * w j * v l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i l j * u i * v j * w l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have s3 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (v i * u j * w l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c j i l * u i * v j * w l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have s4 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (v i * w j * u l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c j l i * u i * v j * w l := by
    calc
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (v i * w j * u l)
          = ∑ j : Fin 6, ∑ i : Fin 6, ∑ l : Fin 6, c j l i * u i * v j * w l := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c j l i * u i * v j * w l :=
            Finset.sum_comm
  have s5 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (w i * u j * v l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c l i j * u i * v j * w l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have s6 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (w i * v j * u l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c l j i * u i * v j * w l := by
    calc
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (w i * v j * u l)
          = ∑ l : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, c l j i * u i * v j * w l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 6, ∑ l : Fin 6, ∑ j : Fin 6, c l j i * u i * v j * w l :=
            Finset.sum_comm
      _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c l j i * u i * v j * w l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s1 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (u i * v j * w l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * u i * v j * w l :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [s1, s2, s3, s4, s5, s6]

private noncomputable def apolar (p q : Euc 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
    polar3 p (eVec i) (eVec j) (eVec l) * polar3 q (eVec i) (eVec j) (eVec l)

private noncomputable def apolarNormSq (p : Euc 6 → ℝ) : ℝ :=
  apolar p p

private lemma apolar_comm (p q : Euc 6 → ℝ) : apolar p q = apolar q p := by
  simp only [apolar, mul_comm]

private lemma apolar_add_right (p q₁ q₂ : Euc 6 → ℝ) :
    apolar p (fun x => q₁ x + q₂ x) = apolar p q₁ + apolar p q₂ := by
  simp only [apolar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [polar3]; ring

private lemma apolar_smul_right (p q : Euc 6 → ℝ) (c : ℝ) :
    apolar p (fun x => c * q x) = c * apolar p q := by
  simp only [apolar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [polar3]; ring

private lemma apolar_smul_left (p q : Euc 6 → ℝ) (c : ℝ) :
    apolar (fun x => c * p x) q = c * apolar p q := by
  rw [apolar_comm, apolar_smul_right, apolar_comm]

private lemma apolar_sum_right {ι : Type*} (s : Finset ι) (p : Euc 6 → ℝ)
    (q : ι → Euc 6 → ℝ) :
    apolar p (fun x => ∑ a ∈ s, q a x) = ∑ a ∈ s, apolar p (q a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [apolar, polar3]
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, q b x) =
        fun x => q a x + ∑ b ∈ s, q b x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, apolar_add_right, ih, Finset.sum_insert ha]

private lemma orth_matrix_row_sum (R : Euc 6 ≃ₗᵢ[ℝ] Euc 6) (a a' : Fin 6) :
    ∑ i : Fin 6, R (eVec i) a * R (eVec i) a' = if a = a' then (1 : ℝ) else 0 := by
  have h1 : ∀ i : Fin 6, R (eVec i) a = @inner ℝ (Euc 6) _ (R.symm (eVec a)) (eVec i) := by
    intro i
    calc
      R (eVec i) a = @inner ℝ (Euc 6) _ (eVec a) (R (eVec i)) := by
        simp [eVec, EuclideanSpace.inner_single_left]
      _ = @inner ℝ (Euc 6) _ (R.symm (eVec a)) (eVec i) := by
        rw [← R.inner_map_map (R.symm (eVec a)) (eVec i), R.apply_symm_apply]
  have h2 : ∀ i : Fin 6, R (eVec i) a' =
      @inner ℝ (Euc 6) _ (R.symm (eVec a')) (eVec i) := by
    intro i
    calc
      R (eVec i) a' = @inner ℝ (Euc 6) _ (eVec a') (R (eVec i)) := by
        simp [eVec, EuclideanSpace.inner_single_left]
      _ = @inner ℝ (Euc 6) _ (R.symm (eVec a')) (eVec i) := by
        rw [← R.inner_map_map (R.symm (eVec a')) (eVec i), R.apply_symm_apply]
  have hval : ∀ (u : Euc 6) (i : Fin 6), @inner ℝ (Euc 6) _ u (eVec i) = u i := by
    intro u i; simp [eVec, EuclideanSpace.inner_single_right]
  calc
    ∑ i : Fin 6, R (eVec i) a * R (eVec i) a'
        = ∑ i : Fin 6, R.symm (eVec a) i * R.symm (eVec a') i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i, h2 i, hval, hval]
    _ = @inner ℝ (Euc 6) _ (R.symm (eVec a)) (R.symm (eVec a')) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    _ = @inner ℝ (Euc 6) _ (eVec a) (eVec a') := R.symm.inner_map_map _ _
    _ = if a = a' then (1 : ℝ) else 0 := inner_eVec a a'

private lemma apolar_comp_linearIsometryEquiv {p q : Euc 6 → ℝ}
    (hp : IsCubicFn p) (hq : IsCubicFn q) (R : Euc 6 ≃ₗᵢ[ℝ] Euc 6) :
    apolar (fun x => p (R x)) (fun x => q (R x)) = apolar p q := by
  obtain ⟨Tp, hTp⟩ := polar3_sym_tensor hp
  obtain ⟨Tq, hTq⟩ := polar3_sym_tensor hq
  have hTp_e : ∀ a b c : Fin 6, polar3 p (eVec a) (eVec b) (eVec c) = Tp a b c := by
    intro a b c
    rw [hTp]
    simp [eVec_apply]
  have hTq_e : ∀ a b c : Fin 6, polar3 q (eVec a) (eVec b) (eVec c) = Tq a b c := by
    intro a b c
    rw [hTq]
    simp [eVec_apply]
  have hpol_p : ∀ i j l : Fin 6,
      polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) =
        ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
          Tp a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c := by
    intro i j l
    have hcomp : polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) =
        polar3 p (R (eVec i)) (R (eVec j)) (R (eVec l)) := by
      simp [polar3, map_add, map_zero]
    rw [hcomp, hTp]
  have hpol_q : ∀ i j l : Fin 6,
      polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
        ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
          Tq a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c := by
    intro i j l
    have hcomp : polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
        polar3 q (R (eVec i)) (R (eVec j)) (R (eVec l)) := by
      simp [polar3, map_add, map_zero]
    rw [hcomp, hTq]
  have hstep1 : ∀ (i j : Fin 6),
      ∑ l : Fin 6,
        polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) *
          polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
      ∑ c : Fin 6,
        (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
        (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') := by
    intro i j
    have hlhs : ∀ l : Fin 6,
        polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) *
          polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
        ∑ c : Fin 6, ∑ c' : Fin 6,
          ((∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
           (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c' * R (eVec i) a' * R (eVec j) b')) *
          (R (eVec l) c * R (eVec l) c') := by
      intro l
      rw [hpol_p, hpol_q]
      have hswap : ∀ (M : Fin 6 → Fin 6 → Fin 6 → ℝ),
          ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
            M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c =
          ∑ c : Fin 6,
            (∑ a : Fin 6, ∑ b : Fin 6, M a b c * R (eVec i) a * R (eVec j) b) *
            R (eVec l) c := by
        intro M
        calc
          ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
              M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c
              = ∑ a : Fin 6, ∑ c : Fin 6, ∑ b : Fin 6,
                  M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c : Fin 6, ∑ a : Fin 6, ∑ b : Fin 6,
                M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun c _ => by simp only [Finset.sum_mul]
      rw [hswap Tp, hswap Tq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by ring
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth_matrix_row_sum]
    simp
  have hstep2 : ∀ i : Fin 6,
      ∑ j : Fin 6, ∑ c : Fin 6,
        (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
        (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') =
      ∑ b : Fin 6, ∑ c : Fin 6,
        (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
        (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') := by
    intro i
    rw [Finset.sum_comm]
    have hmid : ∀ c : Fin 6,
        ∑ j : Fin 6,
          (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
          (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') =
        ∑ b : Fin 6,
          (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
          (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') := by
      intro c
      have hsub : ∀ j : Fin 6,
          (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
          (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') =
          ∑ b : Fin 6, ∑ b' : Fin 6,
            ((∑ a : Fin 6, Tp a b c * R (eVec i) a) *
             (∑ a' : Fin 6, Tq a' b' c * R (eVec i) a')) *
            (R (eVec j) b * R (eVec j) b') := by
        intro j
        have hs : ∀ (M : Fin 6 → Fin 6 → Fin 6 → ℝ),
            ∑ a : Fin 6, ∑ b : Fin 6, M a b c * R (eVec i) a * R (eVec j) b =
            ∑ b : Fin 6, (∑ a : Fin 6, M a b c * R (eVec i) a) * R (eVec j) b := by
          intro M
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => by simp only [Finset.sum_mul]
        rw [hs Tp, hs Tq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b' _ => by ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, orth_matrix_row_sum]
      simp
    simp_rw [hmid]
    exact Finset.sum_comm
  simp only [apolar]
  simp_rw [hstep1, hstep2, hTp_e, hTq_e]
  calc
    ∑ i : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
        (∑ a' : Fin 6, Tq a' b c * R (eVec i) a')
        = ∑ b : Fin 6, ∑ c : Fin 6, ∑ i : Fin 6,
            (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
            (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b : Fin 6, ∑ c : Fin 6, ∑ a : Fin 6, Tp a b c * Tq a b c := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          have hsub : ∀ i : Fin 6,
              (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
              (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') =
              ∑ a : Fin 6, ∑ a' : Fin 6,
                (Tp a b c * Tq a' b c) * (R (eVec i) a * R (eVec i) a') := by
            intro i
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a' _ => by ring
          simp_rw [hsub]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, orth_matrix_row_sum]
          simp
    _ = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, Tp a b c * Tq a b c := by
          calc
            ∑ b : Fin 6, ∑ c : Fin 6, ∑ a : Fin 6, Tp a b c * Tq a b c
                = ∑ b : Fin 6, ∑ a : Fin 6, ∑ c : Fin 6, Tp a b c * Tq a b c :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm

private noncomputable def planeRot (r s : Fin 6) (hr : r ≠ s) (τ : ℝ) :
    Euc 6 ≃ₗᵢ[ℝ] Euc 6 := by
  set c : ℝ := (1 - τ ^ 2) / (1 + τ ^ 2)
  set sn : ℝ := 2 * τ / (1 + τ ^ 2)
  have hcs : c ^ 2 + sn ^ 2 = 1 := by
    have hpos : (1 + τ ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [c, sn]; field_simp; ring
  let fwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x =>
        x + ((c - 1) * x r - sn * x s) • eVec r + (sn * x r + (c - 1) * x s) • eVec s
      map_add' := fun x y => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun a x => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let bwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x =>
        x + ((c - 1) * x r + sn * x s) • eVec r + (-sn * x r + (c - 1) * x s) • eVec s
      map_add' := fun x y => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun a x => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hcoord_f : ∀ (x : Euc 6) (i : Fin 6), fwd x i =
      if i = r then c * x r - sn * x s
      else if i = s then sn * x r + c * x s
      else x i := by
    intro x i
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, eVec_apply]
    by_cases hir : i = r
    · subst hir; simp [hr]; ring
    · by_cases his : i = s
      · subst his; simp [hr.symm]; ring
      · simp [hir, his]
  have hcoord_b : ∀ (x : Euc 6) (i : Fin 6), bwd x i =
      if i = r then c * x r + sn * x s
      else if i = s then -sn * x r + c * x s
      else x i := by
    intro x i
    simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, eVec_apply]
    by_cases hir : i = r
    · subst hir; simp [hr]; ring
    · by_cases his : i = s
      · subst his; simp [hr.symm]; ring
      · simp [hir, his]
  refine
    { toLinearEquiv :=
        { toLinearMap := fwd
          invFun := bwd
          left_inv := fun x => by
            change bwd (fwd x) = x
            ext i
            rw [hcoord_b]
            by_cases hir : i = r
            · rw [if_pos hir, hcoord_f, if_pos rfl, hcoord_f, if_neg hr.symm, if_pos rfl, hir]
              linear_combination x r * hcs
            · by_cases his : i = s
              · rw [if_neg hir, if_pos his, hcoord_f, if_pos rfl, hcoord_f,
                  if_neg hr.symm, if_pos rfl, his]
                linear_combination x s * hcs
              · simp [hir, his, hcoord_f]
          right_inv := fun x => by
            change fwd (bwd x) = x
            ext i
            rw [hcoord_f]
            by_cases hir : i = r
            · rw [if_pos hir, hcoord_b, if_pos rfl, hcoord_b, if_neg hr.symm, if_pos rfl, hir]
              linear_combination x r * hcs
            · by_cases his : i = s
              · rw [if_neg hir, if_pos his, hcoord_b, if_pos rfl, hcoord_b,
                  if_neg hr.symm, if_pos rfl, his]
                linear_combination x s * hcs
              · simp [hir, his, hcoord_b] }
      norm_map' := fun x => by
        have hsq : ∑ i : Fin 6, ‖fwd x i‖ ^ 2 = ∑ i : Fin 6, ‖x i‖ ^ 2 := by
          have hpair : ({r, s} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
          have hrest : ∑ i ∈ Finset.univ \ {r, s}, ‖fwd x i‖ ^ 2 =
              ∑ i ∈ Finset.univ \ {r, s}, ‖x i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              not_or] at hi
            rw [hcoord_f, if_neg hi.2.1, if_neg hi.2.2]
          have htwo : ∑ i ∈ ({r, s} : Finset (Fin 6)), ‖fwd x i‖ ^ 2 =
              ∑ i ∈ ({r, s} : Finset (Fin 6)), ‖x i‖ ^ 2 := by
            rw [Finset.sum_pair hr, Finset.sum_pair hr]
            simp only [Real.norm_eq_abs, sq_abs]
            rw [hcoord_f, if_pos rfl, hcoord_f, if_neg hr.symm, if_pos rfl]
            linear_combination (x r ^ 2 + x s ^ 2) * hcs
          rw [hrest, htwo]
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact congr_arg Real.sqrt hsq }

private lemma apolar_skew_deriv_zero {p : Euc 6 → ℝ} (hp : IsCubicFn p)
    (hdiff : Differentiable ℝ p) (A : Fin 6 → Fin 6 → ℝ)
    (hskew : ∀ i j : Fin 6, A i j + A j i = 0) :
    apolar p (fun x => fderiv ℝ p x (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j)) =
      0 := by
  have hgen : ∀ r s : Fin 6, r ≠ s →
      apolar p (fun x => fderiv ℝ p x (x r • eVec s - x s • eVec r)) = 0 := by
    intro r s hrs
    have h2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) 0 0 := by
      have hp : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using hp.const_add (1 : ℝ)
    have h2_inv : HasDerivAt (fun τ : ℝ => (1 + τ ^ 2)⁻¹) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hcont : ContinuousAt (fun τ : ℝ => -τ / (1 + τ ^ 2)) 0 :=
        (continuous_neg.continuousAt).div (by fun_prop) (by norm_num)
      have htend : Filter.Tendsto (fun τ : ℝ => -τ / (1 + τ ^ 2)) (nhds 0) (nhds 0) := by
        simpa using hcont.tendsto
      refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ0 : τ ≠ 0 := hτ
      have hpos : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
      simp only [zero_add, smul_eq_mul]
      field_simp; ring
    have hc_d : HasDerivAt (fun τ : ℝ => (1 - τ ^ 2) / (1 + τ ^ 2)) 0 0 := by
      have hp : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have h1 : HasDerivAt (fun τ : ℝ => 1 - τ ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp
      have hm := h1.fun_mul h2_inv
      have hval : (0 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹ + (1 - (0 : ℝ) ^ 2) * 0 = 0 := by norm_num
      rw [hval] at hm
      simpa only [div_eq_mul_inv] using hm
    have hsn_d : HasDerivAt (fun τ : ℝ => 2 * τ / (1 + τ ^ 2)) 2 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => 2 * τ) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      have hm := h1.fun_mul h2_inv
      have hval : (2 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹ + 2 * 0 * 0 = 2 := by norm_num
      rw [hval] at hm
      simpa only [div_eq_mul_inv] using hm
    have hrot_d : ∀ x : Euc 6, HasDerivAt (fun τ : ℝ => planeRot r s hrs τ x)
        ((2 : ℝ) • (x r • eVec s - x s • eVec r)) 0 := by
      intro x
      have hd1 : HasDerivAt
          (fun τ : ℝ => (((1 - τ ^ 2) / (1 + τ ^ 2) - 1) * x r -
            (2 * τ / (1 + τ ^ 2)) * x s) • eVec r)
          ((-2 * x s) • eVec r) 0 := by
        have hsc := ((hc_d.sub_const 1).mul_const (x r)).fun_sub (hsn_d.mul_const (x s))
        have hval0 : (0 * x r - 2 * x s : ℝ) = -2 * x s := by ring
        rw [hval0] at hsc
        exact hsc.smul_const (eVec r)
      have hd2 : HasDerivAt
          (fun τ : ℝ => ((2 * τ / (1 + τ ^ 2)) * x r +
            ((1 - τ ^ 2) / (1 + τ ^ 2) - 1) * x s) • eVec s)
          ((2 * x r) • eVec s) 0 := by
        have hsc := (hsn_d.mul_const (x r)).fun_add ((hc_d.sub_const 1).mul_const (x s))
        have hval0 : (2 * x r + 0 * x s : ℝ) = 2 * x r := by ring
        rw [hval0] at hsc
        exact hsc.smul_const (eVec s)
      have hd := ((hasDerivAt_const (0 : ℝ) x).fun_add hd1).fun_add hd2
      have hvec : (0 : Euc 6) + (-2 * x s) • eVec r + (2 * x r) • eVec s =
          (2 : ℝ) • (x r • eVec s - x s • eVec r) := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul]; ring
      rw [hvec] at hd
      exact hd
    have hrot0 : ∀ x : Euc 6, planeRot r s hrs 0 x = x := by
      intro x; ext i
      change (x + (((1 - (0 : ℝ) ^ 2) / (1 + 0 ^ 2) - 1) * x r -
          (2 * 0 / (1 + 0 ^ 2)) * x s) • eVec r +
        ((2 * 0 / (1 + 0 ^ 2)) * x r +
          ((1 - 0 ^ 2) / (1 + 0 ^ 2) - 1) * x s) • eVec s) i = x i
      norm_num
    have hp_d : ∀ x : Euc 6, HasDerivAt (fun τ : ℝ => p (planeRot r s hrs τ x))
        (2 * fderiv ℝ p x (x r • eVec s - x s • eVec r)) 0 := by
      intro x
      have hc := (hdiff (planeRot r s hrs 0 x)).hasFDerivAt.comp_hasDerivAt 0 (hrot_d x)
      rw [hrot0 x, map_smul, smul_eq_mul] at hc
      exact hc
    let q : Euc 6 → ℝ := fun x => fderiv ℝ p x (x r • eVec s - x s • eVec r)
    have hpol_d : ∀ i j l : Fin 6,
        HasDerivAt (fun τ : ℝ =>
          polar3 (fun x => p (planeRot r s hrs τ x)) (eVec i) (eVec j) (eVec l))
          (2 * polar3 q (eVec i) (eVec j) (eVec l)) 0 := by
      intro i j l
      have h := (((((((hp_d (eVec i + eVec j + eVec l)).sub (hp_d (eVec i + eVec j))).sub
        (hp_d (eVec i + eVec l))).sub (hp_d (eVec j + eVec l))).add (hp_d (eVec i))).add
        (hp_d (eVec j))).add (hp_d (eVec l))).sub (hp_d 0)
      have hv : 2 * q (eVec i + eVec j + eVec l) - 2 * q (eVec i + eVec j) -
          2 * q (eVec i + eVec l) - 2 * q (eVec j + eVec l) + 2 * q (eVec i) +
          2 * q (eVec j) + 2 * q (eVec l) - 2 * q 0 =
          2 * polar3 q (eVec i) (eVec j) (eVec l) := by simp only [polar3]; ring
      rw [hv] at h
      exact h
    have hap_d : HasDerivAt
        (fun τ : ℝ => apolarNormSq (fun x => p (planeRot r s hrs τ x)))
        (4 * apolar p q) 0 := by
      have hterm : ∀ i j l : Fin 6,
          HasDerivAt
            (fun τ : ℝ =>
              polar3 (fun x => p (planeRot r s hrs τ x)) (eVec i) (eVec j) (eVec l) *
              polar3 (fun x => p (planeRot r s hrs τ x)) (eVec i) (eVec j) (eVec l))
            (4 * (polar3 p (eVec i) (eVec j) (eVec l) *
              polar3 q (eVec i) (eVec j) (eVec l))) 0 := by
        intro i j l
        have hd := (hpol_d i j l).mul (hpol_d i j l)
        have h0 : polar3 (fun x => p (planeRot r s hrs 0 x)) (eVec i) (eVec j) (eVec l) =
            polar3 p (eVec i) (eVec j) (eVec l) := by
          simp only [hrot0]
        rw [h0] at hd
        have hv : 2 * polar3 q (eVec i) (eVec j) (eVec l) *
            polar3 p (eVec i) (eVec j) (eVec l) +
            polar3 p (eVec i) (eVec j) (eVec l) *
            (2 * polar3 q (eVec i) (eVec j) (eVec l)) =
            4 * (polar3 p (eVec i) (eVec j) (eVec l) *
              polar3 q (eVec i) (eVec j) (eVec l)) := by ring
        rw [hv] at hd
        exact hd
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) fun i _ =>
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) fun j _ =>
          HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) fun l _ => hterm i j l
      have hv : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
          4 * (polar3 p (eVec i) (eVec j) (eVec l) *
            polar3 q (eVec i) (eVec j) (eVec l)) = 4 * apolar p q := by
        simp only [apolar, Finset.mul_sum]
      rw [hv] at hsum
      exact hsum
    have hconst : (fun τ : ℝ => apolarNormSq (fun x => p (planeRot r s hrs τ x))) =
        fun _ => apolarNormSq p := by
      ext τ
      exact apolar_comp_linearIsometryEquiv hp hp (planeRot r s hrs τ)
    have hzero : HasDerivAt
        (fun τ : ℝ => apolarNormSq (fun x => p (planeRot r s hrs τ x))) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 (apolarNormSq p)
    have heq : 4 * apolar p q = 0 := hap_d.unique hzero
    linarith
  have hvec : ∀ x : Euc 6,
      ∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j =
        ∑ i : Fin 6, ∑ j : Fin 6,
          if i = j then (0 : Euc 6)
          else ((A j i / 2) : ℝ) • (x i • eVec j - x j • eVec i) := by
    intro x
    ext m
    simp only [euc_sum_apply, PiLp.smul_apply, smul_eq_mul]
    have hrhs : ∑ i : Fin 6, ∑ j : Fin 6,
        (if i = j then (0 : Euc 6)
         else ((A j i / 2) : ℝ) • (x i • eVec j - x j • eVec i)) m =
        ∑ i : Fin 6, ∑ j : Fin 6,
          ((A j i / 2) * (x i * eVec j m) - (A j i / 2) * (x j * eVec i m)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · subst hij; simp
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hrhs]
    simp only [Finset.sum_sub_distrib]
    have hswap : ∑ i : Fin 6, ∑ j : Fin 6, (A j i / 2) * (x j * eVec i m) =
        ∑ i : Fin 6, ∑ j : Fin 6, -(A j i / 2) * (x i * eVec j m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : A i j = -A j i := by linarith [hskew i j]
      rw [hs]; ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfn : (fun x : Euc 6 =>
      fderiv ℝ p x (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j)) =
      fun x => ∑ i : Fin 6, ∑ j : Fin 6,
        if h : i = j then (0 : ℝ)
        else (A j i / 2) * fderiv ℝ p x (x i • eVec j - x j • eVec i) := by
    ext x
    rw [hvec x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  rw [hfn, apolar_sum_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [apolar_sum_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · simp [hij, apolar, polar3]
  · simp only [dif_neg hij]
    rw [apolar_smul_right, hgen i j hij, mul_zero]

/-! ### Section 4. The complex Hesse pencil on `ℂ³ ≅ ℝ⁶` -/

private noncomputable def omegaC : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omegaC_sq : omegaC ^ 2 = star omegaC := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omegaC, sq, Complex.mul_re, Complex.star_def, Complex.conj_re]; linarith
  · simp only [omegaC, sq, Complex.mul_im, Complex.star_def, Complex.conj_im]; ring

private lemma omegaC_cubed : omegaC ^ 3 = 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ, omegaC_sq]
  apply Complex.ext
  · simp only [omegaC, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.one_re]; linarith
  · simp only [omegaC, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_im, Complex.one_im]; ring

private lemma omegaC_sum : (1 : ℂ) + omegaC + omegaC ^ 2 = 0 := by
  rw [omegaC_sq]
  apply Complex.ext
  · simp only [omegaC, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_re, Complex.zero_re]; ring
  · simp only [omegaC, Complex.add_im, Complex.one_im, Complex.star_def,
      Complex.conj_im, Complex.zero_im]; ring

private lemma omegaC_normSq : Complex.normSq omegaC = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [omegaC, Complex.normSq_mk]
  nlinarith

private lemma omegaC_norm : ‖omegaC‖ = 1 := by
  rw [Complex.norm_def, omegaC_normSq, Real.sqrt_one]

private lemma omegaC_sub_sq_ne_zero : omegaC - omegaC ^ 2 ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  rw [omegaC_sq] at him
  simp only [omegaC, Complex.sub_im, Complex.star_def, Complex.conj_im,
    Complex.zero_im] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma omegaC_pow_mod3 (m : ℕ) : omegaC ^ m = omegaC ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3]
  rw [pow_add, pow_mul, omegaC_cubed, one_pow, one_mul]

private lemma sum_omegaC_pow (p : ℕ) :
    ∑ a : Fin 3, omegaC ^ (p * a.1) = if p % 3 = 0 then (3 : ℂ) else 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
  rw [omegaC_pow_mod3 p, omegaC_pow_mod3 (p * 2)]
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h20 : p * 2 % 3 = 0 := by omega
    rw [if_pos h0, h0, h20]; norm_num
  · have h21 : p * 2 % 3 = 2 := by omega
    rw [if_neg (by omega), h1, h21, pow_one]; exact omegaC_sum
  · have h22 : p * 2 % 3 = 1 := by omega
    rw [if_neg (by omega), h2, h22, pow_one]
    linear_combination omegaC_sum

private noncomputable def toC3 (x : Euc 6) : Fin 3 → ℂ
  | 0 => ⟨x 0, x 1⟩
  | 1 => ⟨x 2, x 3⟩
  | 2 => ⟨x 4, x 5⟩

private noncomputable def fromC3 (z : Fin 3 → ℂ) : Euc 6 :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i =>
    match i with
    | 0 => (z 0).re
    | 1 => (z 0).im
    | 2 => (z 1).re
    | 3 => (z 1).im
    | 4 => (z 2).re
    | 5 => (z 2).im

private lemma toC3_fromC3 (z : Fin 3 → ℂ) : toC3 (fromC3 z) = z := by
  ext j
  fin_cases j <;> apply Complex.ext <;> rfl

private lemma fromC3_toC3 (x : Euc 6) : fromC3 (toC3 x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma normSq_toC3_sum (x : Euc 6) :
    Complex.normSq (toC3 x 0) + Complex.normSq (toC3 x 1) + Complex.normSq (toC3 x 2) =
      ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_six, Real.norm_eq_abs, sq_abs, toC3, Complex.normSq_mk]
  ring

private lemma norm_fromC3_sq (z : Fin 3 → ℂ) :
    ‖fromC3 z‖ ^ 2 =
      Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2) := by
  rw [← normSq_toC3_sum (fromC3 z), toC3_fromC3]

private noncomputable def omegaRot : Euc 6 ≃ₗᵢ[ℝ] Euc 6 := by
  let fwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x => fromC3 fun j => omegaC * toC3 x j
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC] <;> ring }
  let bwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x => fromC3 fun j => omegaC ^ 2 * toC3 x j
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC, sq] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC, sq] <;> ring }
  refine
    { toLinearEquiv :=
        { toLinearMap := fwd
          invFun := bwd
          left_inv := fun x => by
            change fromC3 (fun j => omegaC ^ 2 * toC3 (fromC3 fun l => omegaC * toC3 x l) j) = x
            rw [toC3_fromC3]
            have h : (fun j => omegaC ^ 2 * (omegaC * toC3 x j)) = toC3 x := by
              ext j
              have h3 : omegaC ^ 2 * omegaC = 1 := by
                rw [← omegaC_cubed]; ring
              rw [← mul_assoc, h3, one_mul]
            rw [h, fromC3_toC3]
          right_inv := fun x => by
            change fromC3 (fun j => omegaC * toC3 (fromC3 fun l => omegaC ^ 2 * toC3 x l) j) = x
            rw [toC3_fromC3]
            have h : (fun j => omegaC * (omegaC ^ 2 * toC3 x j)) = toC3 x := by
              ext j
              have h3 : omegaC * omegaC ^ 2 = 1 := by
                rw [← omegaC_cubed]; ring
              rw [← mul_assoc, h3, one_mul]
            rw [h, fromC3_toC3] }
      norm_map' := fun x => by
        have hsq : ‖fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
          change ‖fromC3 (fun j => omegaC * toC3 x j)‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_fromC3_sq]
          simp only [map_mul, omegaC_normSq, one_mul]
          exact normSq_toC3_sum x
        exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq }

private lemma toC3_omegaRot (x : Euc 6) :
    toC3 (omegaRot x) = fun j => omegaC * toC3 x j :=
  toC3_fromC3 (fun j => omegaC * toC3 x j)

private lemma omegaRot_sum_zero (x : Euc 6) :
    x + omegaRot x + omegaRot (omegaRot x) = 0 := by
  have h1 : toC3 (omegaRot x) = fun j => omegaC * toC3 x j := toC3_omegaRot x
  have h2 : toC3 (omegaRot (omegaRot x)) = fun j => omegaC ^ 2 * toC3 x j := by
    change toC3 (fromC3 fun j => omegaC * toC3 (omegaRot x) j) = _
    rw [toC3_fromC3, h1]
    ext j; ring
  have hadd : ∀ j : Fin 3,
      toC3 x j + toC3 (omegaRot x) j + toC3 (omegaRot (omegaRot x)) j = 0 := by
    intro j
    rw [h1, h2]
    calc
      toC3 x j + omegaC * toC3 x j + omegaC ^ 2 * toC3 x j
          = (1 + omegaC + omegaC ^ 2) * toC3 x j := by ring
      _ = 0 := by rw [omegaC_sum, zero_mul]
  ext i
  fin_cases i
  · simpa [toC3] using congr_arg Complex.re (hadd 0)
  · simpa [toC3] using congr_arg Complex.im (hadd 0)
  · simpa [toC3] using congr_arg Complex.re (hadd 1)
  · simpa [toC3] using congr_arg Complex.im (hadd 1)
  · simpa [toC3] using congr_arg Complex.re (hadd 2)
  · simpa [toC3] using congr_arg Complex.im (hadd 2)

private noncomputable def hesseP1 : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
  (MvPolynomial.X 2 ^ 3 - MvPolynomial.C 3 * MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2) +
  (MvPolynomial.X 4 ^ 3 - MvPolynomial.C 3 * MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2)

private noncomputable def hesseP2 : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 -
  MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.X 5 -
  MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 5 -
  MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4

private noncomputable def hesseScale (t : ℝ) : ℝ :=
  3 * Real.sqrt 3 / Real.sqrt (t ^ 2 + 3 * t + 9)

private noncomputable def hessePoly (t : ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.C (hesseScale t) * (hesseP1 - MvPolynomial.C t * hesseP2)

private lemma isHomogeneous_X_cube {k : ℕ} (i : Fin k) :
    (MvPolynomial.X i ^ 3 : MvPolynomial (Fin k) ℝ).IsHomogeneous 3 := by
  simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 3

private lemma isHomogeneous_X_mul3 {k : ℕ} (i j l : Fin k) :
    (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l :
      MvPolynomial (Fin k) ℝ).IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ j)).mul
    (MvPolynomial.isHomogeneous_X ℝ l)

private lemma isHomogeneous_C_mul3 {k : ℕ} (c : ℝ) (i j l : Fin k) :
    (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l :
      MvPolynomial (Fin k) ℝ).IsHomogeneous 3 := by
  have heq : (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l :
      MvPolynomial (Fin k) ℝ) =
      MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l) := by
    ring
  rw [heq]
  simpa using (MvPolynomial.isHomogeneous_C (Fin k) c).mul (isHomogeneous_X_mul3 i j l)

private lemma isHomogeneous_hesseP1 : hesseP1.IsHomogeneous 3 := by
  have hterm : ∀ i j : Fin 6,
      (MvPolynomial.X i ^ 3 - MvPolynomial.C 3 * MvPolynomial.X i * MvPolynomial.X j ^ 2 :
        MvPolynomial (Fin 6) ℝ).IsHomogeneous 3 := by
    intro i j
    have h2 : MvPolynomial.C (3 : ℝ) * MvPolynomial.X i * MvPolynomial.X j ^ 2 =
        MvPolynomial.C 3 * MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X j := by
      ring
    rw [h2]
    exact (isHomogeneous_X_cube i).sub (isHomogeneous_C_mul3 3 i j j)
  exact ((hterm 0 1).add (hterm 2 3)).add (hterm 4 5)

private lemma isHomogeneous_hesseP2 : hesseP2.IsHomogeneous 3 :=
  (((isHomogeneous_X_mul3 0 2 4).sub (isHomogeneous_X_mul3 0 3 5)).sub
    (isHomogeneous_X_mul3 1 2 5)).sub (isHomogeneous_X_mul3 1 3 4)

private lemma isHomogeneous_hessePoly (t : ℝ) : (hessePoly t).IsHomogeneous 3 := by
  have ht : (MvPolynomial.C t * hesseP2).IsHomogeneous 3 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 6) t).mul isHomogeneous_hesseP2
  simpa [hessePoly] using (MvPolynomial.isHomogeneous_C (Fin 6) (hesseScale t)).mul
    (isHomogeneous_hesseP1.sub ht)

private lemma evalEuc_hesseP1 (x : Euc 6) :
    evalEuc hesseP1 x = (toC3 x 0 ^ 3 + toC3 x 1 ^ 3 + toC3 x 2 ^ 3).re := by
  simp only [evalEuc, hesseP1, toC3, map_add, map_sub, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, pow_succ, pow_zero, one_mul,
    Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

private lemma evalEuc_hesseP2 (x : Euc 6) :
    evalEuc hesseP2 x = (toC3 x 0 * toC3 x 1 * toC3 x 2).re := by
  simp only [evalEuc, hesseP2, toC3, map_sub, map_mul, MvPolynomial.eval_X,
    Complex.mul_re, Complex.mul_im]
  ring

private lemma evalEuc_hessePoly (t : ℝ) (x : Euc 6) :
    evalEuc (hessePoly t) x = hesseScale t *
      (toC3 x 0 ^ 3 + toC3 x 1 ^ 3 + toC3 x 2 ^ 3 -
        (t : ℂ) * (toC3 x 0 * toC3 x 1 * toC3 x 2)).re := by
  have hp1 := evalEuc_hesseP1 x
  have hp2 := evalEuc_hesseP2 x
  simp only [evalEuc] at hp1 hp2
  simp only [evalEuc, hessePoly, map_mul, map_sub, MvPolynomial.eval_C, hp1, hp2,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma evalEuc_hessePoly_omegaRot (t : ℝ) (x : Euc 6) :
    evalEuc (hessePoly t) (omegaRot x) = evalEuc (hessePoly t) x := by
  rw [evalEuc_hessePoly, evalEuc_hessePoly, toC3_omegaRot]
  congr 2
  have h1 : ∀ z : ℂ, (omegaC * z) ^ 3 = z ^ 3 := fun z => by
    rw [mul_pow, omegaC_cubed, one_mul]
  have h2 : (omegaC * toC3 x 0) * (omegaC * toC3 x 1) * (omegaC * toC3 x 2) =
      toC3 x 0 * toC3 x 1 * toC3 x 2 := by
    calc
      (omegaC * toC3 x 0) * (omegaC * toC3 x 1) * (omegaC * toC3 x 2)
          = omegaC ^ 3 * (toC3 x 0 * toC3 x 1 * toC3 x 2) := by ring
      _ = toC3 x 0 * toC3 x 1 * toC3 x 2 := by rw [omegaC_cubed, one_mul]
  rw [h1, h1, h1, h2]

/-! ### Section 5. Exact sphere bound and 18-point extremal orbit for `hessePoly t` -/

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h1 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  have h2 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
  nlinarith

private lemma hesse_factor_normSq_le (z₀ z₁ z₂ : ℂ)
    (hsum : Complex.normSq z₀ + Complex.normSq z₁ + Complex.normSq z₂ = 1) :
    Complex.normSq (z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3 - 3 * (z₀ * z₁ * z₂)) ≤ 1 := by
  set A : ℂ := z₀ + z₁ + z₂
  set B : ℂ := z₀ + omegaC * z₁ + omegaC ^ 2 * z₂
  set C : ℂ := z₀ + omegaC ^ 2 * z₁ + omegaC * z₂
  have hfac : z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3 - 3 * (z₀ * z₁ * z₂) = A * B * C := by
    have hBC : B * C = z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 - z₀ * z₁ - z₀ * z₂ - z₁ * z₂ := by
      simp only [B, C]
      linear_combination (z₀ * (z₁ + z₂) + (omegaC - 1) * (z₁ ^ 2 + z₂ ^ 2) +
        (1 - omegaC + omegaC ^ 2) * (z₁ * z₂)) * omegaC_sum
    rw [mul_assoc A B C, hBC]
    simp only [A]; ring
  have hunit : Complex.normSq A + Complex.normSq B + Complex.normSq C = 3 := by
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hns : ∀ w : ℂ, Complex.normSq w = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [Complex.normSq_apply]; ring
    simp only [A, B, C, omegaC_sq, hns] at hsum ⊢
    simp only [omegaC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    have h3 : Real.sqrt 3 ^ 2 = 3 := by linarith
    calc
      _ = 3 * (z₀.re ^ 2 + z₀.im ^ 2 + (z₁.re ^ 2 + z₁.im ^ 2) +
            (z₂.re ^ 2 + z₂.im ^ 2)) +
          (Real.sqrt 3 ^ 2 - 3) *
            ((z₁.re ^ 2 + z₁.im ^ 2 + z₂.re ^ 2 + z₂.im ^ 2) / 2 -
              z₁.re * z₂.re - z₁.im * z₂.im) := by ring
      _ = 3 := by rw [hsum, h3]; ring
  rw [hfac, map_mul, map_mul]
  have ham := am_gm_three (Complex.normSq_nonneg A) (Complex.normSq_nonneg B)
    (Complex.normSq_nonneg C)
  rw [hunit] at ham
  linarith

private lemma complex_three_square_ineq (z₀ z₁ z₂ : ℂ) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) :
    -(2 * ((z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3) * star (z₀ * z₁ * z₂)).re) ≤
      Complex.normSq z₀ ^ 2 * Complex.normSq z₁ ^ 2 / Complex.normSq z₂ +
      Complex.normSq z₀ ^ 2 * Complex.normSq z₂ ^ 2 / Complex.normSq z₁ +
      Complex.normSq z₁ ^ 2 * Complex.normSq z₂ ^ 2 / Complex.normSq z₀ := by
  set r₀ : ℝ := ‖z₀‖
  set r₁ : ℝ := ‖z₁‖
  set r₂ : ℝ := ‖z₂‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hz₀
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hz₁
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr hz₂
  set X : ℝ := Complex.normSq z₀
  set Y : ℝ := Complex.normSq z₁
  set Z : ℝ := Complex.normSq z₂
  have hX : X = r₀ ^ 2 := Complex.normSq_eq_norm_sq z₀
  have hY : Y = r₁ ^ 2 := Complex.normSq_eq_norm_sq z₁
  have hZ : Z = r₂ ^ 2 := Complex.normSq_eq_norm_sq z₂
  set P : ℂ := z₀ * z₁ * z₂
  have hPnorm : ‖P‖ = r₀ * r₁ * r₂ := by simp [P, r₀, r₁, r₂]
  have hPpos : 0 < ‖P‖ := by rw [hPnorm]; positivity
  set u : ℂ := P / (‖P‖ : ℂ)
  set v₀ : ℂ := z₀ ^ 3 / ((r₀ ^ 3 : ℝ) : ℂ)
  set v₁ : ℂ := z₁ ^ 3 / ((r₁ ^ 3 : ℝ) : ℂ)
  set v₂ : ℂ := z₂ ^ 3 / ((r₂ ^ 3 : ℝ) : ℂ)
  have hu_ns : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [u, hPpos.ne']
  have hv₀_ns : Complex.normSq v₀ = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [v₀, r₀, hr₀.ne']
  have hv₁_ns : Complex.normSq v₁ = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [v₁, r₁, hr₁.ne']
  have hv₂_ns : Complex.normSq v₂ = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [v₂, r₂, hr₂.ne']
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu_ns, Complex.ofReal_one]
  have hv₂_mul : v₂ * star v₂ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hv₂_ns, Complex.ofReal_one]
  have hv_prod : v₀ * v₁ * v₂ = u ^ 3 := by
    have h0 : ((r₀ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    have h1 : ((r₁ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have h2 : ((r₂ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
    simp only [v₀, v₁, v₂, u, P, hPnorm, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp
  set α : ℝ := X * Y / r₂
  set β : ℝ := X * Z / r₁
  set γ : ℝ := Y * Z / r₀
  set W₁ : ℂ := (α : ℂ) * u
  set W₂ : ℂ := (β : ℂ) * v₀
  set W₃ : ℂ := (γ : ℂ) * (u ^ 2 * star v₁)
  have hnonneg : 0 ≤ Complex.normSq (W₁ + W₂ + W₃) := Complex.normSq_nonneg _
  have hexp : Complex.normSq (W₁ + W₂ + W₃) =
      Complex.normSq W₁ + Complex.normSq W₂ + Complex.normSq W₃ +
      2 * (W₁ * star W₂).re + 2 * (W₁ * star W₃).re + 2 * (W₂ * star W₃).re := by
    simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hW₁ : Complex.normSq W₁ = X ^ 2 * Y ^ 2 / Z := by
    simp only [W₁, α, map_mul, Complex.normSq_ofReal, hu_ns, mul_one, hZ]
    field_simp
  have hW₂ : Complex.normSq W₂ = X ^ 2 * Z ^ 2 / Y := by
    simp only [W₂, β, map_mul, Complex.normSq_ofReal, hv₀_ns, mul_one, hY]
    field_simp
  have hW₃ : Complex.normSq W₃ = Y ^ 2 * Z ^ 2 / X := by
    have hst : Complex.normSq (star v₁) = 1 := by
      rw [Complex.star_def, Complex.normSq_conj, hv₁_ns]
    simp only [W₃, γ, map_mul, map_pow, Complex.normSq_ofReal, hu_ns, hst,
      one_pow, mul_one, hX]
    field_simp
  have hP_eq : P = ((r₀ * r₁ * r₂ : ℝ) : ℂ) * u := by
    simp only [u, hPnorm]
    have hne : ((r₀ * r₁ * r₂ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hz₀_eq : z₀ ^ 3 = ((r₀ ^ 3 : ℝ) : ℂ) * v₀ := by
    simp only [v₀]
    have hne : ((r₀ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hz₁_eq : z₁ ^ 3 = ((r₁ ^ 3 : ℝ) : ℂ) * v₁ := by
    simp only [v₁]
    have hne : ((r₁ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hz₂_eq : z₂ ^ 3 = ((r₂ ^ 3 : ℝ) : ℂ) * v₂ := by
    simp only [v₂]
    have hne : ((r₂ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hab : α * β = r₀ ^ 3 * (r₀ * r₁ * r₂) := by
    simp only [α, β, hX, hY, hZ]; field_simp
  have hag : α * γ = r₁ ^ 3 * (r₀ * r₁ * r₂) := by
    simp only [α, γ, hX, hY, hZ]; field_simp
  have hbg : β * γ = r₂ ^ 3 * (r₀ * r₁ * r₂) := by
    simp only [β, γ, hX, hY, hZ]; field_simp
  have hc12 : (W₁ * star W₂).re = (z₀ ^ 3 * star P).re := by
    have h1 : W₁ * star W₂ = ((α * β : ℝ) : ℂ) * (u * star v₀) := by
      simp only [W₁, W₂, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]; ring
    have h2 : z₀ ^ 3 * star P =
        ((r₀ ^ 3 * (r₀ * r₁ * r₂) : ℝ) : ℂ) * (v₀ * star u) := by
      rw [hz₀_eq, hP_eq]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    have hre : (u * star v₀).re = (v₀ * star u).re := by
      simp [Complex.mul_re]; ring
    have hmul_ofReal : ∀ (a : ℝ) (z : ℂ), ((a : ℂ) * z).re = a * z.re := fun a z => by
      simp [Complex.mul_re]
    rw [h1, h2, hab, hmul_ofReal, hmul_ofReal, hre]
  have hc13 : (W₁ * star W₃).re = (z₁ ^ 3 * star P).re := by
    have huu : u * star (u ^ 2) = star u := by
      rw [star_pow, sq, ← mul_assoc, hu_mul, one_mul]
    have h1 : W₁ * star W₃ = ((α * γ : ℝ) : ℂ) * (v₁ * star u) := by
      calc
        W₁ * star W₃ = ((α * γ : ℝ) : ℂ) * ((u * star (u ^ 2)) * v₁) := by
          simp only [W₁, W₃, star_mul, star_star, Complex.ofReal_mul]
          rw [Complex.star_def, Complex.conj_ofReal]; ring
        _ = ((α * γ : ℝ) : ℂ) * (v₁ * star u) := by rw [huu, mul_comm (star u) v₁]
    have h2 : z₁ ^ 3 * star P =
        ((r₁ ^ 3 * (r₀ * r₁ * r₂) : ℝ) : ℂ) * (v₁ * star u) := by
      rw [hz₁_eq, hP_eq]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [h1, h2, hag]
  have hc23 : (W₂ * star W₃).re = (z₂ ^ 3 * star P).re := by
    have hv01 : v₀ * v₁ * star (u ^ 2) = u * star v₂ := by
      calc
        v₀ * v₁ * star (u ^ 2)
            = (v₀ * v₁ * v₂) * star v₂ * star (u ^ 2) := by
              rw [mul_assoc (v₀ * v₁) v₂ (star v₂), hv₂_mul, mul_one]
        _ = u ^ 3 * star (u ^ 2) * star v₂ := by rw [hv_prod]; ring
        _ = u * (u * star u) * (u * star u) * star v₂ := by
              rw [star_pow]; ring
        _ = u * star v₂ := by rw [hu_mul]; ring
    have h1 : W₂ * star W₃ = ((β * γ : ℝ) : ℂ) * (u * star v₂) := by
      calc
        W₂ * star W₃ = ((β * γ : ℝ) : ℂ) * (v₀ * v₁ * star (u ^ 2)) := by
          simp only [W₂, W₃, star_mul, star_star, Complex.ofReal_mul]
          rw [Complex.star_def, Complex.conj_ofReal]; ring
        _ = ((β * γ : ℝ) : ℂ) * (u * star v₂) := by rw [hv01]
    have h2 : z₂ ^ 3 * star P =
        ((r₂ ^ 3 * (r₀ * r₁ * r₂) : ℝ) : ℂ) * (v₂ * star u) := by
      rw [hz₂_eq, hP_eq]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    have hre : (u * star v₂).re = (v₂ * star u).re := by
      simp [Complex.mul_re]; ring
    have hmul_ofReal : ∀ (a : ℝ) (z : ℂ), ((a : ℂ) * z).re = a * z.re := fun a z => by
      simp [Complex.mul_re]
    rw [h1, h2, hbg, hmul_ofReal, hmul_ofReal, hre]
  rw [hexp, hW₁, hW₂, hW₃, hc12, hc13, hc23] at hnonneg
  have hadd : ((z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3) * star P).re =
      (z₀ ^ 3 * star P).re + (z₁ ^ 3 * star P).re + (z₂ ^ 3 * star P).re := by
    simp [add_mul]
  linarith

private lemma isBoundedHomog_hessePoly {t : ℝ} (ht : 30 ≤ t) :
    IsBoundedHomog 3 6 (hessePoly t) := by
  refine ⟨isHomogeneous_hessePoly t, fun x hx => ?_⟩
  set z₀ := toC3 x 0
  set z₁ := toC3 x 1
  set z₂ := toC3 x 2
  set X : ℝ := Complex.normSq z₀
  set Y : ℝ := Complex.normSq z₁
  set Z : ℝ := Complex.normSq z₂
  have hX : 0 ≤ X := Complex.normSq_nonneg z₀
  have hY : 0 ≤ Y := Complex.normSq_nonneg z₁
  have hZ : 0 ≤ Z := Complex.normSq_nonneg z₂
  have hXYZ : X + Y + Z = 1 := by
    simpa [X, Y, Z, z₀, z₁, z₂, hx] using normSq_toC3_sum x
  set S : ℂ := z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3
  set P : ℂ := z₀ * z₁ * z₂
  set D : ℂ := S - 3 * P
  set s : ℝ := t - 3
  have hs : 27 ≤ s := by linarith
  have hD_le : Complex.normSq D ≤ 1 := hesse_factor_normSq_le z₀ z₁ z₂ hXYZ
  set r : ℝ := X * Y * Z
  have hr_nn : 0 ≤ r := by positivity
  have hP_ns : Complex.normSq P = r := by simp [P, r, X, Y, Z, map_mul]
  have hr_27 : r ≤ 1 / 27 := by
    have ham := am_gm_three hX hY hZ
    rw [hXYZ] at ham
    linarith
  have hmain_33 : 33 * r - 2 * (S * star P).re ≤ 4 / 3 := by
    rcases le_or_gt r (1 / 36) with hr_small | hr_large
    · have hP_norm : ‖P‖ ≤ 1 / 6 := by
        have hsq : ‖P‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, hP_ns]
          linarith
        exact le_of_sq_le_sq hsq (by norm_num)
      have hrj_le : ∀ w : ℂ, Complex.normSq w ≤ 1 → ‖w‖ ^ 3 ≤ Complex.normSq w := by
        intro w hw
        rw [Complex.normSq_eq_norm_sq] at hw ⊢
        have hn : ‖w‖ ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
        have hnn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
        calc
          ‖w‖ ^ 3 = ‖w‖ ^ 2 * ‖w‖ := by ring
          _ ≤ ‖w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hn hnn
          _ = ‖w‖ ^ 2 := mul_one _
      have hS_norm : ‖S‖ ≤ 1 := by
        calc
          ‖S‖ ≤ ‖z₀ ^ 3 + z₁ ^ 3‖ + ‖z₂ ^ 3‖ := norm_add_le _ _
          _ ≤ ‖z₀ ^ 3‖ + ‖z₁ ^ 3‖ + ‖z₂ ^ 3‖ := by linarith [norm_add_le (z₀ ^ 3) (z₁ ^ 3)]
          _ = ‖z₀‖ ^ 3 + ‖z₁‖ ^ 3 + ‖z₂‖ ^ 3 := by simp [norm_pow]
          _ ≤ X + Y + Z := by
                have h0 := hrj_le z₀ (by linarith)
                have h1 := hrj_le z₁ (by linarith)
                have h2 := hrj_le z₂ (by linarith)
                linarith
          _ = 1 := hXYZ
      have hre_bound : -(S * star P).re ≤ 1 / 6 := by
        calc
          -(S * star P).re ≤ |(S * star P).re| := neg_le_abs _
          _ ≤ ‖S * star P‖ := Complex.abs_re_le_norm _
          _ = ‖S‖ * ‖P‖ := by rw [norm_mul, norm_star]
          _ ≤ 1 * (1 / 6) := mul_le_mul hS_norm hP_norm (norm_nonneg _) zero_le_one
          _ = 1 / 6 := one_mul _
      linarith
    · have hr_pos : 0 < r := lt_trans (by norm_num) hr_large
      have hX_pos : 0 < X := by
        by_contra h; have h0 : X = 0 := le_antisymm (not_lt.mp h) hX
        simp [r, h0] at hr_pos
      have hY_pos : 0 < Y := by
        by_contra h; have h0 : Y = 0 := le_antisymm (not_lt.mp h) hY
        simp [r, h0] at hr_pos
      have hZ_pos : 0 < Z := by
        by_contra h; have h0 : Z = 0 := le_antisymm (not_lt.mp h) hZ
        simp [r, h0] at hr_pos
      have h3sq := complex_three_square_ineq z₀ z₁ z₂
        (Complex.normSq_pos.mp hX_pos) (Complex.normSq_pos.mp hY_pos)
        (Complex.normSq_pos.mp hZ_pos)
      have hfrac : X ^ 2 * Y ^ 2 / Z + X ^ 2 * Z ^ 2 / Y + Y ^ 2 * Z ^ 2 / X =
          (X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3) / r := by
        have hX0 : X ≠ 0 := hX_pos.ne'
        have hY0 : Y ≠ 0 := hY_pos.ne'
        have hZ0 : Z ≠ 0 := hZ_pos.ne'
        simp only [r]; field_simp
      set q : ℝ := X * Y + Y * Z + Z * X
      have hq_nn : 0 ≤ q := by positivity
      have hq_le : q ≤ 1 / 3 := by
        have hsq : 0 ≤ (X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2 := by positivity
        have hid : (X + Y + Z) ^ 2 - 3 * q =
            ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2) / 2 := by
          simp only [q]; ring
        nlinarith
      have hsym : X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3 =
          q ^ 3 - 3 * q * r + 3 * r ^ 2 := by
        calc
          X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3
              = q ^ 3 - 3 * q * r * (X + Y + Z) + 3 * r ^ 2 := by simp only [q, r]; ring
          _ = q ^ 3 - 3 * q * r + 3 * r ^ 2 := by rw [hXYZ, mul_one]
      have hq_bound : q ^ 3 - 3 * q * r + 3 * r ^ 2 ≤ 1 / 27 - r + 3 * r ^ 2 := by
        have hfac : (1 / 27 - r + 3 * r ^ 2) - (q ^ 3 - 3 * q * r + 3 * r ^ 2) =
            (1 / 3 - q) * (1 / 9 + q / 3 + q ^ 2 - 3 * r) := by ring
        have h1 : 0 ≤ 1 / 3 - q := by linarith
        have h2 : 0 ≤ 1 / 9 + q / 3 + q ^ 2 - 3 * r := by
          have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
          linarith
        have hm : 0 ≤ (1 / 3 - q) * (1 / 9 + q / 3 + q ^ 2 - 3 * r) := mul_nonneg h1 h2
        linarith
      have hpoly : 33 * r ^ 2 + (X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3) ≤
          4 / 3 * r := by
        have hprod : 0 ≤ (1 / 27 - r) * (36 * r - 1) :=
          mul_nonneg (by linarith) (by linarith)
        have hexp : (1 / 27 - r) * (36 * r - 1) =
            (7 / 3) * r - 36 * r ^ 2 - 1 / 27 := by ring
        rw [hsym]
        linarith
      have hdiv : 33 * r + (X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3) / r ≤
          4 / 3 := by
        rw [← le_sub_iff_add_le', div_le_iff₀ hr_pos]
        linarith
      rw [hfrac] at h3sq
      linarith
  have hns_total : Complex.normSq (S - (t : ℂ) * P) ≤ (t ^ 2 + 3 * t + 9) / 27 := by
    have hsplit : S - (t : ℂ) * P = D - (s : ℂ) * P := by
      simp only [D, s, Complex.ofReal_sub, Complex.ofReal_ofNat]; ring
    have hexp : Complex.normSq (D - (s : ℂ) * P) =
        Complex.normSq D - 2 * s * (D * star P).re + s ^ 2 * r := by
      rw [← hP_ns]
      simp only [Complex.normSq_apply, Complex.star_def, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hDP : (D * star P).re = (S * star P).re - 3 * r := by
      have h1 : D * star P = S * star P - 3 * (P * star P) := by simp only [D]; ring
      rw [h1, Complex.star_def, Complex.mul_conj, hP_ns]
      simp [Complex.sub_re, Complex.mul_re]
    have hdiff : Complex.normSq (D - (s : ℂ) * P) - (t ^ 2 + 3 * t + 9) / 27 =
        (Complex.normSq D - 1) +
          s * ((33 * r - 2 * (S * star P).re - 4 / 3) + (s - 27) * (r - 1 / 27)) := by
      rw [hexp, hDP]
      have ht_eq : t = s + 3 := by simp [s]
      rw [ht_eq]; ring
    have hterm2 : (33 * r - 2 * (S * star P).re - 4 / 3) + (s - 27) * (r - 1 / 27) ≤ 0 := by
      have hmul : (s - 27) * (r - 1 / 27) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hs_mul : s * ((33 * r - 2 * (S * star P).re - 4 / 3) +
        (s - 27) * (r - 1 / 27)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hterm2
    rw [hsplit]
    linarith
  have hden_pos : 0 < t ^ 2 + 3 * t + 9 := by nlinarith
  have hsc_pos : 0 < hesseScale t := by
    simp only [hesseScale]; positivity
  change |evalEuc (hessePoly t) x| ≤ 1
  rw [evalEuc_hessePoly, abs_mul, abs_of_pos hsc_pos]
  have habs_le : |(S - (t : ℂ) * P).re| ≤ Real.sqrt ((t ^ 2 + 3 * t + 9) / 27) := by
    calc
      |(S - (t : ℂ) * P).re| ≤ ‖S - (t : ℂ) * P‖ := Complex.abs_re_le_norm _
      _ = Real.sqrt (Complex.normSq (S - (t : ℂ) * P)) := Complex.norm_def _
      _ ≤ Real.sqrt ((t ^ 2 + 3 * t + 9) / 27) := Real.sqrt_le_sqrt hns_total
  have hcancel : hesseScale t * Real.sqrt ((t ^ 2 + 3 * t + 9) / 27) = 1 := by
    simp only [hesseScale]
    rw [Real.sqrt_div hden_pos.le]
    have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
      have h1 : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h27]
    have hs1 : Real.sqrt (t ^ 2 + 3 * t + 9) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hs3 : (3 : ℝ) * Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  calc
    hesseScale t * |(S - (t : ℂ) * P).re|
        ≤ hesseScale t * Real.sqrt ((t ^ 2 + 3 * t + 9) / 27) :=
          mul_le_mul_of_nonneg_left habs_le hsc_pos.le
    _ = 1 := hcancel

private lemma exists_unit_cube_root {ζ : ℂ} (hns : Complex.normSq ζ = 1)
    (hre : 0 < ζ.re) (him : 0 < ζ.im) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ u ^ 3 = ζ := by
  have hre_lt : ζ.re < 1 := by
    have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      rw [Complex.normSq_apply] at hns; linarith
    have him2 : 0 < ζ.im ^ 2 := sq_pos_of_pos him
    nlinarith
  let poly : ℝ → ℝ := fun c => 4 * c ^ 3 - 3 * c
  have hcont : ContinuousOn poly (Icc (1 / 2 : ℝ) 1) := by fun_prop
  have hmem : ζ.re ∈ Icc (poly (1 / 2)) (poly 1) := by
    simp only [poly]
    constructor <;> linarith
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hpc⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hc_gt : 1 / 2 < c := by
    rcases eq_or_lt_of_le hc_lo with rfl | hlt
    · simp only [poly] at hpc; linarith
    · exact hlt
  have hc_lt : c < 1 := by
    rcases eq_or_lt_of_le hc_hi with rfl | hlt
    · simp only [poly] at hpc; linarith
    · exact hlt
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [s, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - c ^ 2)]; ring
  let u : ℂ := ⟨c, s⟩
  have hu_ns : Complex.normSq u = 1 := by
    simp only [u, Complex.normSq_mk]; linarith
  refine ⟨u, hu_ns, ?_⟩
  have hu3_re : (u ^ 3).re = ζ.re := by
    have h1 : (u ^ 3).re = 4 * c ^ 3 - 3 * c := by
      simp only [u, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      linear_combination -3 * c * hcs
    rw [h1]; exact hpc
  have hu3_im_pos : 0 < (u ^ 3).im := by
    have h1 : (u ^ 3).im = s * (4 * c ^ 2 - 1) := by
      simp only [u, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      linear_combination -s * hcs
    rw [h1]
    exact mul_pos hs_pos (by nlinarith)
  have hu3_ns : Complex.normSq (u ^ 3) = 1 := by rw [map_pow, hu_ns, one_pow]
  have him_sq : (u ^ 3).im ^ 2 = ζ.im ^ 2 := by
    rw [Complex.normSq_apply] at hu3_ns hns
    nlinarith
  have hu3_im : (u ^ 3).im = ζ.im :=
    eq_of_sq_eq_sq hu3_im_pos.le him.le him_sq
  exact Complex.ext hu3_re hu3_im

private noncomputable def orbitPtPlus (u : ℂ) (a b : Fin 3) : Euc 6 :=
  let c : ℕ := (7 - a.1 - b.1) % 3
  fromC3 fun j =>
    match j with
    | 0 => omegaC ^ a.1 * u / (Real.sqrt 3 : ℂ)
    | 1 => omegaC ^ b.1 * u / (Real.sqrt 3 : ℂ)
    | 2 => omegaC ^ c * u / (Real.sqrt 3 : ℂ)

private noncomputable def orbitPtMinus (u : ℂ) (a b : Fin 3) : Euc 6 :=
  let c : ℕ := (8 - a.1 - b.1) % 3
  fromC3 fun j =>
    match j with
    | 0 => omegaC ^ a.1 * star u / (Real.sqrt 3 : ℂ)
    | 1 => omegaC ^ b.1 * star u / (Real.sqrt 3 : ℂ)
    | 2 => omegaC ^ c * star u / (Real.sqrt 3 : ℂ)

private lemma exists_hesse_extremal_orbit {t : ℝ} (ht : 0 < t) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧
      (∀ a b : Fin 3, ‖orbitPtPlus u a b‖ = 1 ∧
        evalEuc (hessePoly t) (orbitPtPlus u a b) = 1) ∧
      (∀ a b : Fin 3, ‖orbitPtMinus u a b‖ = 1 ∧
        evalEuc (hessePoly t) (orbitPtMinus u a b) = 1) := by
  have hden_pos : 0 < t ^ 2 + 3 * t + 9 := by nlinarith
  set D : ℝ := Real.sqrt (t ^ 2 + 3 * t + 9)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hden_pos
  have hD_sq : D ^ 2 = t ^ 2 + 3 * t + 9 := Real.sq_sqrt hden_pos.le
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set w : ℂ := 3 - (t : ℂ) * omegaC
  have hw_ns : Complex.normSq w = t ^ 2 + 3 * t + 9 := by
    simp only [w, omegaC, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    nlinarith
  set ζ : ℂ := star w / (D : ℂ)
  have hζ_ns : Complex.normSq ζ = 1 := by
    have hsw : Complex.normSq (star w) = t ^ 2 + 3 * t + 9 := by
      rw [Complex.star_def, Complex.normSq_conj, hw_ns]
    simp only [ζ, map_div₀, Complex.normSq_ofReal, hsw]
    have hD2 : D * D = t ^ 2 + 3 * t + 9 := by linarith [hD_sq]
    rw [hD2, div_self hden_pos.ne']
  have hζ_re : 0 < ζ.re := by
    have h1 : ζ.re = (3 + t / 2) / D := by
      simp only [ζ, w, omegaC, Complex.div_ofReal_re, Complex.star_def, map_sub,
        map_mul, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      norm_num; ring
    rw [h1]; exact div_pos (by linarith) hD_pos
  have hζ_im : 0 < ζ.im := by
    have h1 : ζ.im = t * (Real.sqrt 3 / 2) / D := by
      have h3im : ((3 : ℂ)).im = 0 := rfl
      simp only [ζ, w, omegaC, Complex.div_ofReal_im, Complex.star_def, map_sub,
        map_mul, Complex.conj_ofReal, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, h3im]
      ring
    rw [h1]; exact div_pos (by positivity) hD_pos
  obtain ⟨u, hu_ns, hu3⟩ := exists_unit_cube_root hζ_ns hζ_re hζ_im
  have hterm_ns : ∀ (k : ℕ) (v : ℂ), Complex.normSq v = 1 →
      Complex.normSq (omegaC ^ k * v / (Real.sqrt 3 : ℂ)) = 1 / 3 := by
    intro k v hv
    rw [map_div₀, map_mul, map_pow, omegaC_normSq, one_pow, one_mul, hv,
      Complex.normSq_ofReal]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by nlinarith
    rw [h3]
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_cube : ((Real.sqrt 3 : ℂ)) ^ 3 = ((3 * Real.sqrt 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq3]
  have hw_u3 : (w * u ^ 3).re = D := by
    rw [hu3]
    have h1 : w * (star w / (D : ℂ)) = (((t ^ 2 + 3 * t + 9) / D : ℝ) : ℂ) := by
      rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj, hw_ns, Complex.ofReal_div]
    rw [h1, Complex.ofReal_re, ← hD_sq, sq, mul_div_cancel_right₀ D hD_pos.ne']
  refine ⟨u, hu_ns, fun a b => ?_, fun a b => ?_⟩
  · constructor
    · have hsq : ‖orbitPtPlus u a b‖ ^ 2 = 1 := by
        simp only [orbitPtPlus, norm_fromC3_sq, hterm_ns _ u hu_ns]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (orbitPtPlus u a b)])
    · rw [evalEuc_hessePoly]
      simp only [orbitPtPlus, toC3_fromC3]
      set c : ℕ := (7 - a.1 - b.1) % 3
      have hmod : (a.1 + b.1 + c) % 3 = 1 := by have := a.2; have := b.2; omega
      have hprod_om : omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c = omegaC := by
        rw [← pow_add, ← pow_add, omegaC_pow_mod3, hmod, pow_one]
      have hcube_om : ∀ k : ℕ, (omegaC ^ k) ^ 3 = 1 := fun k => by
        rw [← pow_mul, mul_comm, pow_mul, omegaC_cubed, one_pow]
      have hval : (omegaC ^ a.1 * u / (Real.sqrt 3 : ℂ)) ^ 3 +
          (omegaC ^ b.1 * u / (Real.sqrt 3 : ℂ)) ^ 3 +
          (omegaC ^ c * u / (Real.sqrt 3 : ℂ)) ^ 3 -
          (t : ℂ) * ((omegaC ^ a.1 * u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ b.1 * u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ c * u / (Real.sqrt 3 : ℂ))) =
          w * u ^ 3 / ((3 * Real.sqrt 3 : ℝ) : ℂ) := by
        simp only [div_pow, mul_pow, hcube_om, one_mul]
        have hm : (omegaC ^ a.1 * u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ b.1 * u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ c * u / (Real.sqrt 3 : ℂ)) =
            (omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c) * u ^ 3 /
              (Real.sqrt 3 : ℂ) ^ 3 := by ring
        rw [hm, hprod_om, hs3_cube]
        simp only [w]; ring
      rw [hval, Complex.div_ofReal_re, hw_u3]
      simp only [hesseScale, D]
      have h1 : (3 : ℝ) * Real.sqrt 3 ≠ 0 := by positivity
      have h2 : D ≠ 0 := hD_pos.ne'
      field_simp
  · have hsu_ns : Complex.normSq (star u) = 1 := by
      simpa [Complex.star_def] using hu_ns
    constructor
    · have hsq : ‖orbitPtMinus u a b‖ ^ 2 = 1 := by
        simp only [orbitPtMinus, norm_fromC3_sq, hterm_ns _ (star u) hsu_ns]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (orbitPtMinus u a b)])
    · rw [evalEuc_hessePoly]
      simp only [orbitPtMinus, toC3_fromC3]
      set c : ℕ := (8 - a.1 - b.1) % 3
      have hmod : (a.1 + b.1 + c) % 3 = 2 := by have := a.2; have := b.2; omega
      have hprod_om : omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c = star omegaC := by
        rw [← pow_add, ← pow_add, omegaC_pow_mod3, hmod, omegaC_sq]
      have hcube_om : ∀ k : ℕ, (omegaC ^ k) ^ 3 = 1 := fun k => by
        rw [← pow_mul, mul_comm, pow_mul, omegaC_cubed, one_pow]
      have hval : (omegaC ^ a.1 * star u / (Real.sqrt 3 : ℂ)) ^ 3 +
          (omegaC ^ b.1 * star u / (Real.sqrt 3 : ℂ)) ^ 3 +
          (omegaC ^ c * star u / (Real.sqrt 3 : ℂ)) ^ 3 -
          (t : ℂ) * ((omegaC ^ a.1 * star u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ b.1 * star u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ c * star u / (Real.sqrt 3 : ℂ))) =
          star (w * u ^ 3) / ((3 * Real.sqrt 3 : ℝ) : ℂ) := by
        simp only [div_pow, mul_pow, hcube_om, one_mul]
        have hm : (omegaC ^ a.1 * star u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ b.1 * star u / (Real.sqrt 3 : ℂ)) *
            (omegaC ^ c * star u / (Real.sqrt 3 : ℂ)) =
            (omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c) * (star u) ^ 3 /
              (Real.sqrt 3 : ℂ) ^ 3 := by ring
        rw [hm, hprod_om, hs3_cube]
        have hsw : star (w * u ^ 3) = (3 - (t : ℂ) * star omegaC) * (star u) ^ 3 := by
          simp only [w, star_mul, star_sub, star_pow, star_ofNat]
          have htc : star (t : ℂ) = (t : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [htc]; ring
        rw [hsw]; ring
      have hre_star : (star (w * u ^ 3)).re = D := by
        rw [Complex.star_def, Complex.conj_re, hw_u3]
      rw [hval, Complex.div_ofReal_re, hre_star]
      simp only [hesseScale, D]
      have h1 : (3 : ℝ) * Real.sqrt 3 ≠ 0 := by positivity
      have h2 : D ≠ 0 := hD_pos.ne'
      field_simp

/-! ### Section 6. Hermitian vanishing ideal and Stiefel critical-point rigidity -/

private def IsQuadFn (Q : Euc 6 → ℝ) : Prop :=
  ∃ B : Fin 6 → Fin 6 → ℝ, ∀ x : Euc 6, Q x = ∑ i : Fin 6, ∑ j : Fin 6, B i j * x i * x j

private lemma quadFn_complex_decomp {Q : Euc 6 → ℝ} (hQ : IsQuadFn Q) :
    ∃ (a₀ a₁ a₂ : ℝ) (b₀ b₁ b₂ c₀₁ c₁₂ c₀₂ d₀₁ d₁₂ d₀₂ : ℂ),
      ∀ x : Euc 6,
        let z := toC3 x
        Q x = a₀ * Complex.normSq (z 0) + a₁ * Complex.normSq (z 1) +
          a₂ * Complex.normSq (z 2) +
          (b₀ * z 0 ^ 2).re + (b₁ * z 1 ^ 2).re + (b₂ * z 2 ^ 2).re +
          (c₀₁ * (z 0 * star (z 1))).re + (c₁₂ * (z 1 * star (z 2))).re +
          (c₀₂ * (z 0 * star (z 2))).re +
          (d₀₁ * (z 0 * z 1)).re + (d₁₂ * (z 1 * z 2)).re + (d₀₂ * (z 0 * z 2)).re := by
  rcases hQ with ⟨B, hB⟩
  let S : Fin 6 → Fin 6 → ℝ := fun i j => B i j + B j i
  refine ⟨(B 0 0 + B 1 1) / 2, (B 2 2 + B 3 3) / 2, (B 4 4 + B 5 5) / 2,
    ⟨(B 0 0 - B 1 1) / 2, -S 0 1 / 2⟩,
    ⟨(B 2 2 - B 3 3) / 2, -S 2 3 / 2⟩,
    ⟨(B 4 4 - B 5 5) / 2, -S 4 5 / 2⟩,
    ⟨(S 0 2 + S 1 3) / 2, (S 0 3 - S 1 2) / 2⟩,
    ⟨(S 2 4 + S 3 5) / 2, (S 2 5 - S 3 4) / 2⟩,
    ⟨(S 0 4 + S 1 5) / 2, (S 0 5 - S 1 4) / 2⟩,
    ⟨(S 0 2 - S 1 3) / 2, -(S 0 3 + S 1 2) / 2⟩,
    ⟨(S 2 4 - S 3 5) / 2, -(S 2 5 + S 3 4) / 2⟩,
    ⟨(S 0 4 - S 1 5) / 2, -(S 0 5 + S 1 4) / 2⟩,
    fun x => ?_⟩
  rw [hB]
  simp only [Fin.sum_univ_six, S, toC3, Complex.normSq_mk, sq, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma fourier_re_grid (m n p q : ℕ) (w : ℂ) :
    ∑ a : Fin 3, ∑ b : Fin 3,
      omegaC ^ (m * a.1 + n * b.1) * (((w * omegaC ^ (p * a.1 + q * b.1)).re : ℝ) : ℂ) =
    (if (m + p) % 3 = 0 ∧ (n + q) % 3 = 0 then (9 / 2 : ℂ) * w else 0) +
    (if (m + 2 * p) % 3 = 0 ∧ (n + 2 * q) % 3 = 0 then (9 / 2 : ℂ) * star w else 0) := by
  have hre : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + star z) / 2 := fun z => by
    apply Complex.ext <;> simp
  have hstar_om : ∀ k : ℕ, star (omegaC ^ k) = omegaC ^ (2 * k) := fun k => by
    rw [star_pow, ← omegaC_sq, ← pow_mul]
  have hterm : ∀ a b : Fin 3,
      omegaC ^ (m * a.1 + n * b.1) * (((w * omegaC ^ (p * a.1 + q * b.1)).re : ℝ) : ℂ) =
      (w / 2) * (omegaC ^ ((m + p) * a.1) * omegaC ^ ((n + q) * b.1)) +
      (star w / 2) * (omegaC ^ ((m + 2 * p) * a.1) * omegaC ^ ((n + 2 * q) * b.1)) := by
    intro a b
    rw [hre, star_mul, hstar_om]
    have h1 : omegaC ^ ((m + p) * a.1) * omegaC ^ ((n + q) * b.1) =
        omegaC ^ (m * a.1) * omegaC ^ (n * b.1) *
          (omegaC ^ (p * a.1) * omegaC ^ (q * b.1)) := by
      simp only [← pow_add]; congr 1; ring
    have h2 : omegaC ^ ((m + 2 * p) * a.1) * omegaC ^ ((n + 2 * q) * b.1) =
        omegaC ^ (m * a.1) * omegaC ^ (n * b.1) *
          omegaC ^ (2 * (p * a.1 + q * b.1)) := by
      simp only [← pow_add]; congr 1; ring
    rw [h1, h2, pow_add (a := omegaC) (m := m * a.1), pow_add (a := omegaC) (m := p * a.1)]
    ring
  have hgrid : ∀ r s : ℕ,
      ∑ a : Fin 3, ∑ b : Fin 3, omegaC ^ (r * a.1) * omegaC ^ (s * b.1) =
        if r % 3 = 0 ∧ s % 3 = 0 then (9 : ℂ) else 0 := by
    intro r s
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_omegaC_pow]
    by_cases hr : r % 3 = 0 <;> by_cases hs : s % 3 = 0 <;> (simp [hr, hs]; try norm_num)
  have hsplit : ∑ a : Fin 3, ∑ b : Fin 3,
      omegaC ^ (m * a.1 + n * b.1) * (((w * omegaC ^ (p * a.1 + q * b.1)).re : ℝ) : ℂ) =
      (w / 2) * (∑ a : Fin 3, ∑ b : Fin 3,
        omegaC ^ ((m + p) * a.1) * omegaC ^ ((n + q) * b.1)) +
      (star w / 2) * (∑ a : Fin 3, ∑ b : Fin 3,
        omegaC ^ ((m + 2 * p) * a.1) * omegaC ^ ((n + 2 * q) * b.1)) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit, hgrid, hgrid]
  congr 1
  · split_ifs <;> ring
  · split_ifs <;> ring

private lemma quadFn_omegaRot_eq_of_orbit_zero {Q : Euc 6 → ℝ} (hQ : IsQuadFn Q)
    {u : ℂ} (hu : Complex.normSq u = 1)
    (hplus : ∀ a b : Fin 3, Q (orbitPtPlus u a b) = 0)
    (hminus : ∀ a b : Fin 3, Q (orbitPtMinus u a b) = 0) :
    ∀ x : Euc 6, Q (omegaRot x) = Q x := by
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, c₀₁, c₁₂, c₀₂, d₀₁, d₁₂, d₀₂, hdecomp⟩ :=
    quadFn_complex_decomp hQ
  have hu_ne : u ≠ 0 := Complex.normSq_pos.mp (by linarith)
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
  have hsu2_ne : (star u) ^ 2 ≠ 0 := pow_ne_zero 2 (star_ne_zero.mpr hu_ne)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, hsq3]; norm_num
  have hgrid_eval : ∀ (k : ℕ) (v : ℂ), Complex.normSq v = 1 →
      ∀ a b : Fin 3,
        3 * Q (fromC3 fun j =>
          match j with
          | 0 => omegaC ^ a.1 * v / (Real.sqrt 3 : ℂ)
          | 1 => omegaC ^ b.1 * v / (Real.sqrt 3 : ℂ)
          | 2 => omegaC ^ ((6 + k - a.1 - b.1) % 3) * v / (Real.sqrt 3 : ℂ)) =
        ((a₀ + a₁ + a₂ : ℝ) * omegaC ^ (0 * a.1 + 0 * b.1)).re +
        ((b₀ * v ^ 2 + d₁₂ * omegaC ^ k * v ^ 2) * omegaC ^ (2 * a.1 + 0 * b.1)).re +
        ((b₁ * v ^ 2 + d₀₂ * omegaC ^ k * v ^ 2) * omegaC ^ (0 * a.1 + 2 * b.1)).re +
        ((b₂ * omegaC ^ (2 * k) * v ^ 2 + d₀₁ * v ^ 2) *
          omegaC ^ (1 * a.1 + 1 * b.1)).re +
        ((c₀₁ + c₁₂ * omegaC ^ (2 * k)) * omegaC ^ (1 * a.1 + 2 * b.1)).re +
        ((c₀₂ * omegaC ^ (2 * k)) * omegaC ^ (2 * a.1 + 1 * b.1)).re := by
    intro k v hv a b
    rw [hdecomp]
    simp only [toC3_fromC3]
    set c : ℕ := (6 + k - a.1 - b.1) % 3
    have ha := a.2; have hb := b.2
    have hns_t : ∀ r : ℕ,
        Complex.normSq (omegaC ^ r * v / (Real.sqrt 3 : ℂ)) = 1 / 3 := by
      intro r
      rw [map_div₀, map_mul, map_pow, omegaC_normSq, one_pow, one_mul, hv,
        Complex.normSq_ofReal]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by nlinarith
      rw [h3]
    have hsq_t : ∀ r : ℕ,
        (omegaC ^ r * v / (Real.sqrt 3 : ℂ)) ^ 2 = (omegaC ^ (2 * r) * v ^ 2) / 3 := by
      intro r; rw [div_pow, mul_pow, ← pow_mul, mul_comm r 2, hcs3]
    have hmul_t : ∀ r s : ℕ,
        (omegaC ^ r * v / (Real.sqrt 3 : ℂ)) * (omegaC ^ s * v / (Real.sqrt 3 : ℂ)) =
        (omegaC ^ (r + s) * v ^ 2) / 3 := by
      intro r s
      calc
        (omegaC ^ r * v / (Real.sqrt 3 : ℂ)) * (omegaC ^ s * v / (Real.sqrt 3 : ℂ))
            = (omegaC ^ r * omegaC ^ s) * v ^ 2 / (Real.sqrt 3 : ℂ) ^ 2 := by ring
        _ = (omegaC ^ (r + s) * v ^ 2) / 3 := by rw [← pow_add, hcs3]
    have hconj_t : ∀ r s : ℕ,
        (omegaC ^ r * v / (Real.sqrt 3 : ℂ)) *
          star (omegaC ^ s * v / (Real.sqrt 3 : ℂ)) =
        omegaC ^ (r + 2 * s) / 3 := by
      intro r s
      have hso : star (omegaC ^ s) = omegaC ^ (2 * s) := by
        rw [star_pow, ← omegaC_sq, ← pow_mul]
      have hvv : v * star v = 1 := by
        rw [Complex.star_def, Complex.mul_conj, hv, Complex.ofReal_one]
      have hsr : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := Complex.conj_ofReal _
      calc
        (omegaC ^ r * v / (Real.sqrt 3 : ℂ)) *
            star (omegaC ^ s * v / (Real.sqrt 3 : ℂ))
            = (omegaC ^ r * omegaC ^ (2 * s)) * (v * star v) /
              (Real.sqrt 3 : ℂ) ^ 2 := by
              rw [star_div₀, star_mul, hso, hsr]; ring
        _ = omegaC ^ (r + 2 * s) / 3 := by rw [← pow_add, hvv, mul_one, hcs3]
    have hc2 : omegaC ^ (2 * c) = omegaC ^ (2 * k) * omegaC ^ (a.1 + b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (2 * c), omegaC_pow_mod3 (2 * k + (a.1 + b.1))]
      congr 1; omega
    have hbc : omegaC ^ (b.1 + c) = omegaC ^ k * omegaC ^ (2 * a.1) := by
      rw [← pow_add, omegaC_pow_mod3 (b.1 + c), omegaC_pow_mod3 (k + 2 * a.1)]
      congr 1; omega
    have hac : omegaC ^ (a.1 + c) = omegaC ^ k * omegaC ^ (2 * b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (a.1 + c), omegaC_pow_mod3 (k + 2 * b.1)]
      congr 1; omega
    have hbc_s : omegaC ^ (b.1 + 2 * c) = omegaC ^ (2 * k) * omegaC ^ (a.1 + 2 * b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (b.1 + 2 * c),
        omegaC_pow_mod3 (2 * k + (a.1 + 2 * b.1))]
      congr 1; omega
    have hac_s : omegaC ^ (a.1 + 2 * c) = omegaC ^ (2 * k) * omegaC ^ (2 * a.1 + b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (a.1 + 2 * c),
        omegaC_pow_mod3 (2 * k + (2 * a.1 + b.1))]
      congr 1; omega
    simp only [hns_t, hsq_t, hmul_t, hconj_t, hc2, hbc, hac, hbc_s, hac_s,
      zero_mul, add_zero, zero_add, one_mul, pow_zero, mul_one, pow_add]
    have hdiv3 : ∀ z w : ℂ, (z * (w / 3)).re = (z * w).re / 3 := fun z w => by
      have h : z * (w / 3) = (z * w) / ((3 : ℝ) : ℂ) := by norm_num; ring
      rw [h, Complex.div_ofReal_re]
    simp only [hdiv3, Complex.ofReal_re, add_mul]
    simp only [Complex.add_re, mul_assoc]
    ring
  have hproj : ∀ (k : ℕ) (v : ℂ), Complex.normSq v = 1 →
      (∀ a b : Fin 3, Q (fromC3 fun j =>
        match j with
        | 0 => omegaC ^ a.1 * v / (Real.sqrt 3 : ℂ)
        | 1 => omegaC ^ b.1 * v / (Real.sqrt 3 : ℂ)
        | 2 => omegaC ^ ((6 + k - a.1 - b.1) % 3) * v / (Real.sqrt 3 : ℂ)) = 0) →
      (b₀ + d₁₂ * omegaC ^ k) * v ^ 2 = 0 ∧
      (b₁ + d₀₂ * omegaC ^ k) * v ^ 2 = 0 ∧
      (b₂ * omegaC ^ (2 * k) + d₀₁) * v ^ 2 = 0 := by
    intro k v hv hzero
    have hsum : ∀ m n : ℕ,
        ∑ a : Fin 3, ∑ b : Fin 3, omegaC ^ (m * a.1 + n * b.1) *
          ((( ((a₀ + a₁ + a₂ : ℝ) * omegaC ^ (0 * a.1 + 0 * b.1)).re +
              ((b₀ * v ^ 2 + d₁₂ * omegaC ^ k * v ^ 2) *
                omegaC ^ (2 * a.1 + 0 * b.1)).re +
              ((b₁ * v ^ 2 + d₀₂ * omegaC ^ k * v ^ 2) *
                omegaC ^ (0 * a.1 + 2 * b.1)).re +
              ((b₂ * omegaC ^ (2 * k) * v ^ 2 + d₀₁ * v ^ 2) *
                omegaC ^ (1 * a.1 + 1 * b.1)).re +
              ((c₀₁ + c₁₂ * omegaC ^ (2 * k)) * omegaC ^ (1 * a.1 + 2 * b.1)).re +
              ((c₀₂ * omegaC ^ (2 * k)) * omegaC ^ (2 * a.1 + 1 * b.1)).re : ℝ) : ℂ)) =
        0 := by
      intro m n
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [← hgrid_eval k v hv a b, hzero a b, mul_zero, Complex.ofReal_zero, mul_zero]
    have h10 := hsum 1 0
    have h01 := hsum 0 1
    have h22 := hsum 2 2
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib, fourier_re_grid]
      at h10 h01 h22
    norm_num at h10 h01 h22
    refine ⟨?_, ?_, ?_⟩
    · have h : (9 / 2 : ℂ) * ((b₀ + d₁₂ * omegaC ^ k) * v ^ 2) = 0 := by
        linear_combination h10
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · have h : (9 / 2 : ℂ) * ((b₁ + d₀₂ * omegaC ^ k) * v ^ 2) = 0 := by
        linear_combination h01
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · have h : (9 / 2 : ℂ) * ((b₂ * omegaC ^ (2 * k) + d₀₁) * v ^ 2) = 0 := by
        linear_combination h22
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hp1 := hproj 1 u hu hplus
  have hp2 := hproj 2 (star u) (by simpa [Complex.star_def] using hu) hminus
  have h1p : b₀ + d₁₂ * omegaC = 0 := by
    simpa [pow_one] using (mul_eq_zero.mp hp1.1).resolve_right hu2_ne
  have h1m : b₀ + d₁₂ * omegaC ^ 2 = 0 :=
    (mul_eq_zero.mp hp2.1).resolve_right hsu2_ne
  have hd₁₂ : d₁₂ = 0 := by
    have h : d₁₂ * (omegaC - omegaC ^ 2) = 0 := by linear_combination h1p - h1m
    exact (mul_eq_zero.mp h).resolve_right omegaC_sub_sq_ne_zero
  have hb₀ : b₀ = 0 := by rw [hd₁₂, zero_mul, add_zero] at h1p; exact h1p
  have h2p : b₁ + d₀₂ * omegaC = 0 := by
    simpa [pow_one] using (mul_eq_zero.mp hp1.2.1).resolve_right hu2_ne
  have h2m : b₁ + d₀₂ * omegaC ^ 2 = 0 :=
    (mul_eq_zero.mp hp2.2.1).resolve_right hsu2_ne
  have hd₀₂ : d₀₂ = 0 := by
    have h : d₀₂ * (omegaC - omegaC ^ 2) = 0 := by linear_combination h2p - h2m
    exact (mul_eq_zero.mp h).resolve_right omegaC_sub_sq_ne_zero
  have hb₁ : b₁ = 0 := by rw [hd₀₂, zero_mul, add_zero] at h2p; exact h2p
  have h3p : b₂ * omegaC ^ 2 + d₀₁ = 0 :=
    (mul_eq_zero.mp hp1.2.2).resolve_right hu2_ne
  have h3m : b₂ * omegaC + d₀₁ = 0 := by
    have h4 : omegaC ^ (2 * 2) = omegaC := by rw [omegaC_pow_mod3]; norm_num
    rw [h4] at hp2
    exact (mul_eq_zero.mp hp2.2.2).resolve_right hsu2_ne
  have hb₂ : b₂ = 0 := by
    have h : b₂ * (omegaC - omegaC ^ 2) = 0 := by linear_combination h3m - h3p
    exact (mul_eq_zero.mp h).resolve_right omegaC_sub_sq_ne_zero
  have hd₀₁ : d₀₁ = 0 := by rw [hb₂, zero_mul, zero_add] at h3p; exact h3p
  intro x
  rw [hdecomp (omegaRot x), hdecomp x]
  simp only [hb₀, hb₁, hb₂, hd₀₁, hd₁₂, hd₀₂, zero_mul, Complex.zero_re, add_zero]
  have hrot : toC3 (omegaRot x) = fun j => omegaC * toC3 x j := toC3_omegaRot x
  have hns_inv : ∀ z : ℂ, Complex.normSq (omegaC * z) = Complex.normSq z := fun z => by
    rw [map_mul, omegaC_normSq, one_mul]
  have hconj_inv : ∀ z w : ℂ, (omegaC * z) * star (omegaC * w) = z * star w := by
    intro z w
    have hoo : omegaC * star omegaC = 1 := by
      rw [Complex.star_def, Complex.mul_conj, omegaC_normSq, Complex.ofReal_one]
    calc
      (omegaC * z) * star (omegaC * w) = (omegaC * star omegaC) * (z * star w) := by
        rw [star_mul]; ring
      _ = z * star w := by rw [hoo, one_mul]
  simp only [hrot, hns_inv, hconj_inv]

private lemma apolar_hesse_mul_omegaInv_zero (t : ℝ) (L : Euc 6 →ₗ[ℝ] ℝ)
    {Q : Euc 6 → ℝ} (hQ : IsQuadFn Q) (hinv : ∀ x : Euc 6, Q (omegaRot x) = Q x) :
    apolar (evalEuc (hessePoly t)) (fun x => L x * Q x) = 0 := by
  have hpf : IsCubicFn (evalEuc (hessePoly t)) :=
    isCubicFn_evalEuc (isHomogeneous_hessePoly t)
  have hcub : IsCubicFn (fun x => L x * Q x) := by
    rcases hQ with ⟨B, hB⟩
    refine ⟨fun i j l => L (eVec i) * B j l, fun x => ?_⟩
    have hLx : L x = ∑ i : Fin 6, x i * L (eVec i) := by
      conv_lhs => rw [← sum_smul_eVec x]
      simp [map_sum, map_smul, smul_eq_mul]
    change L x * Q x = _
    rw [hLx, hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h1 : apolar (evalEuc (hessePoly t)) (fun x => L x * Q x) =
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot x) * Q x) := by
    have hc := apolar_comp_linearIsometryEquiv hpf hcub omegaRot
    simp only [evalEuc_hessePoly_omegaRot, hinv] at hc
    exact hc.symm
  have h2 : apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot x) * Q x) =
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot (omegaRot x)) * Q x) := by
    have hcub' : IsCubicFn (fun x => L (omegaRot x) * Q x) := by
      let L' : Euc 6 →ₗ[ℝ] ℝ := L.comp omegaRot.toLinearEquiv.toLinearMap
      rcases hQ with ⟨B, hB⟩
      refine ⟨fun i j l => L' (eVec i) * B j l, fun x => ?_⟩
      have hLx : L' x = ∑ i : Fin 6, x i * L' (eVec i) := by
        conv_lhs => rw [← sum_smul_eVec x]
        simp [map_sum, map_smul, smul_eq_mul]
      change L' x * Q x = _
      rw [hLx, hB, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hc := apolar_comp_linearIsometryEquiv hpf hcub' omegaRot
    simp only [evalEuc_hessePoly_omegaRot, hinv] at hc
    exact hc.symm
  have hsum : apolar (evalEuc (hessePoly t)) (fun x => L x * Q x) +
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot x) * Q x) +
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot (omegaRot x)) * Q x) = 0 := by
    rw [← apolar_add_right, ← apolar_add_right]
    have hzero : (fun x : Euc 6 =>
        L x * Q x + L (omegaRot x) * Q x + L (omegaRot (omegaRot x)) * Q x) =
        fun _ => 0 := by
      ext x
      have hL : L x + L (omegaRot x) + L (omegaRot (omegaRot x)) = 0 := by
        rw [← map_add, ← map_add, omegaRot_sum_zero, map_zero]
      calc
        L x * Q x + L (omegaRot x) * Q x + L (omegaRot (omegaRot x)) * Q x
            = (L x + L (omegaRot x) + L (omegaRot (omegaRot x))) * Q x := by ring
        _ = 0 := by rw [hL, zero_mul]
    rw [hzero]
    simp [apolar, polar3]
  linarith

private lemma normal_fderiv_zero_at_max {N : ℕ} {F : MvPolynomial (Fin N) ℝ}
    (hF : IsBoundedHomog 3 N F) {v ξ : Euc N} (hv : ‖v‖ = 1) (hFv : evalEuc F v = 1)
    (horth : @inner ℝ (Euc N) _ v ξ = 0) :
    fderiv ℝ (evalEuc F) v ξ = 0 := by
  let φ : ℝ → ℝ := fun s => evalEuc F (v + s • ξ)
  let ψ : ℝ → ℝ := fun s => (1 + s ^ 2 * ‖ξ‖ ^ 2) * Real.sqrt (1 + s ^ 2 * ‖ξ‖ ^ 2)
  have hle : ∀ s : ℝ, φ s ≤ ψ s := by
    intro s
    have hnsq : ‖v + s • ξ‖ ^ 2 = 1 + s ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_add_sq_real, hv, one_pow, inner_smul_right, horth, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hpos : 0 < 1 + s ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have hnorm : ‖v + s • ξ‖ = Real.sqrt (1 + s ^ 2 * ‖ξ‖ ^ 2) := by
      rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
    have hn_pos : 0 < ‖v + s • ξ‖ := by rw [hnorm]; exact Real.sqrt_pos.mpr hpos
    set w : Euc N := ‖v + s • ξ‖⁻¹ • (v + s • ξ)
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn_pos.ne']
    have hFw : evalEuc F w ≤ 1 := (abs_le.mp (hF.2 w hw)).2
    have hhom : evalEuc F w = ‖v + s • ξ‖⁻¹ ^ 3 * φ s := evalEuc_smul hF.1 _ _
    have hcube : ‖v + s • ξ‖ ^ 3 = ψ s := by
      calc
        ‖v + s • ξ‖ ^ 3 = ‖v + s • ξ‖ ^ 2 * ‖v + s • ξ‖ := by ring
        _ = ψ s := by rw [hnsq, hnorm]
    have hmul := mul_le_mul_of_nonneg_left hFw (pow_nonneg hn_pos.le 3)
    rw [hhom, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow,
      one_mul, mul_one, hcube] at hmul
    exact hmul
  have hφ_d : HasDerivAt φ (fderiv ℝ (evalEuc F) v ξ) 0 := by
    have hin : HasDerivAt (fun s : ℝ => v + s • ξ) ξ 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add v
      simpa using h1
    have hF_d : HasFDerivAt (evalEuc F) (fderiv ℝ (evalEuc F) v) (v + (0 : ℝ) • ξ) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_evalEuc F).differentiable (by simp) v).hasFDerivAt
    exact hF_d.comp_hasDerivAt 0 hin
  have hψ_d : HasDerivAt ψ 0 0 := by
    have hq : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖ξ‖ ^ 2) 0 0 := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 * ‖ξ‖ ^ 2)
          (2 * (0 : ℝ) ^ 1 * ‖ξ‖ ^ 2) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖ξ‖ ^ 2)
      have h1 := hp.const_add (1 : ℝ)
      simpa using h1
    have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * ‖ξ‖ ^ 2)) 0 0 := by
      simpa using hq.sqrt (by norm_num)
    have hm := hq.fun_mul hsq
    have hv0 : (0 : ℝ) * Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖ξ‖ ^ 2) +
        (1 + (0 : ℝ) ^ 2 * ‖ξ‖ ^ 2) * 0 = 0 := by norm_num
    rw [hv0] at hm
    exact hm
  have hdiff_d : HasDerivAt (fun s => ψ s - φ s) (-fderiv ℝ (evalEuc F) v ξ) 0 := by
    have hs := hψ_d.fun_sub hφ_d
    rw [zero_sub] at hs
    exact hs
  have hzero_d : -fderiv ℝ (evalEuc F) v ξ = 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff_d
    have h0 : ψ 0 - φ 0 = 0 := by simp [ψ, φ, hFv]
    have hseq_pos : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ => one_div _,
         Filter.Eventually.of_forall fun _ => Set.mem_compl_singleton_iff.mpr
           (inv_ne_zero (by positivity))⟩
    have hseq_neg : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
           have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
             fun _ => one_div _
           simpa using h0.neg,
         Filter.Eventually.of_forall fun _ => Set.mem_compl_singleton_iff.mpr
           (neg_ne_zero.mpr (inv_ne_zero (by positivity)))⟩
    have hge0 : 0 ≤ -fderiv ℝ (evalEuc F) v ξ := ge_of_tendsto (hslope.comp hseq_pos)
      (Filter.Eventually.of_forall fun n => by
        dsimp only [Function.comp_def]
        simp only [zero_add, smul_eq_mul, h0, sub_zero]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (hle _)))
    have hle0 : -fderiv ℝ (evalEuc F) v ξ ≤ 0 := le_of_tendsto (hslope.comp hseq_neg)
      (Filter.Eventually.of_forall fun n => by
        dsimp only [Function.comp_def]
        simp only [zero_add, smul_eq_mul, h0, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (inv_nonpos.mpr (neg_nonpos.mpr (by positivity)))
          (sub_nonneg.mpr (hle _)))
    exact le_antisymm hle0 hge0
  linarith

private lemma isQuadFn_fderiv_comp {N : ℕ} {F : MvPolynomial (Fin N) ℝ}
    (hF : F.IsHomogeneous 3) (U : Euc 6 →ₗᵢ[ℝ] Euc N) (ξ : Euc N) :
    IsQuadFn (fun x => fderiv ℝ (evalEuc F) (U x) ξ) := by
  obtain ⟨c, hc⟩ := isCubicForm_of_homog3 hF
  have hfd : ∀ z : Euc N,
      fderiv ℝ (evalEuc F) z ξ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
          c a b d * (ξ a * z b * z d + z a * ξ b * z d + z a * z b * ξ d) := by
    intro z
    have hhas : HasFDerivAt (evalEuc F)
        (∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
          c a b d •
            ((z b * z d) • (EuclideanSpace.proj a : Euc N →L[ℝ] ℝ) +
             (z a * z d) • (EuclideanSpace.proj b : Euc N →L[ℝ] ℝ) +
             (z a * z b) • (EuclideanSpace.proj d : Euc N →L[ℝ] ℝ))) z := by
      have heq : evalEuc F = fun y =>
          ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, c a b d * (y a * y b * y d) := by
        ext y; rw [hc y]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        HasFDerivAt.fun_sum fun d _ => ?_
      have pa := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt (x := z)
      have pb := (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt (x := z)
      have pd := (EuclideanSpace.proj (𝕜 := ℝ) d).hasFDerivAt (x := z)
      have hprod := ((pa.mul pb).mul pd).const_mul (c a b d)
      have heq_clm : c a b d •
          ((z b * z d) • (EuclideanSpace.proj a : Euc N →L[ℝ] ℝ) +
           (z a * z d) • (EuclideanSpace.proj b : Euc N →L[ℝ] ℝ) +
           (z a * z b) • (EuclideanSpace.proj d : Euc N →L[ℝ] ℝ)) =
          c a b d •
            ((z a * z b) • (EuclideanSpace.proj d : Euc N →L[ℝ] ℝ) +
              z d • (z a • (EuclideanSpace.proj b : Euc N →L[ℝ] ℝ) +
                z b • (EuclideanSpace.proj a : Euc N →L[ℝ] ℝ))) := by
        ext v
        simp only [smul_apply, add_apply, EuclideanSpace.proj, smul_eq_mul]
        change c a b d * (z b * z d * v a + z a * z d * v b + z a * z b * v d) =
          c a b d * (z a * z b * v d + z d * (z a * v b + z b * v a))
        ring
      rw [heq_clm]
      exact hprod
    rw [hhas.fderiv]
    simp only [sum_apply, smul_apply, add_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have hpa : ∀ i : Fin N, (EuclideanSpace.proj i : Euc N →L[ℝ] ℝ) ξ = ξ i := fun _ => rfl
    simp only [hpa]; ring
  have hlin : ∀ (a : Fin N) (x : Euc 6), U x a = ∑ i : Fin 6, U (eVec i) a * x i := by
    intro a x
    conv_lhs => rw [← sum_smul_eVec x]
    simp [map_sum, map_smul, mul_comm]
  refine ⟨fun i j => ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
      c a b d * (ξ a * U (eVec i) b * U (eVec j) d +
        U (eVec i) a * ξ b * U (eVec j) d +
        U (eVec i) a * U (eVec j) b * ξ d), fun x => ?_⟩
  change fderiv ℝ (evalEuc F) (U x) ξ = _
  rw [hfd (U x)]
  have hterm : ∀ a b d : Fin N,
      c a b d * (ξ a * U x b * U x d + U x a * ξ b * U x d + U x a * U x b * ξ d) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        (c a b d * (ξ a * U (eVec i) b * U (eVec j) d +
          U (eVec i) a * ξ b * U (eVec j) d +
          U (eVec i) a * U (eVec j) b * ξ d)) * x i * x j := by
    intro a b d
    simp only [hlin a x, hlin b x, hlin d x]
    have hmul2 : ∀ (p q : Fin 6 → ℝ) (r : ℝ),
        r * (∑ i : Fin 6, p i * x i) * (∑ j : Fin 6, q j * x j) =
        ∑ i : Fin 6, ∑ j : Fin 6, r * p i * q j * x i * x j := by
      intro p q r
      calc
        r * (∑ i : Fin 6, p i * x i) * (∑ j : Fin 6, q j * x j)
            = (∑ i : Fin 6, r * (p i * x i)) * (∑ j : Fin 6, q j * x j) :=
              congr_arg (· * ∑ j : Fin 6, q j * x j)
                (Finset.mul_sum Finset.univ (fun i : Fin 6 => p i * x i) r)
        _ = ∑ i : Fin 6, (r * (p i * x i)) * (∑ j : Fin 6, q j * x j) := by
              rw [Finset.sum_mul]
        _ = ∑ i : Fin 6, ∑ j : Fin 6, r * p i * q j * x i * x j :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
    have h1 := hmul2 (fun i => U (eVec i) b) (fun j => U (eVec j) d) (ξ a)
    have h2 := hmul2 (fun i => U (eVec i) a) (fun j => U (eVec j) d) (ξ b)
    have h3 := hmul2 (fun i => U (eVec i) a) (fun j => U (eVec j) b) (ξ d)
    have h2' : (∑ i : Fin 6, U (eVec i) a * x i) * ξ b *
        (∑ j : Fin 6, U (eVec j) d * x j) =
        ξ b * (∑ i : Fin 6, U (eVec i) a * x i) *
        (∑ j : Fin 6, U (eVec j) d * x j) := by ring
    have h3' : (∑ i : Fin 6, U (eVec i) a * x i) *
        (∑ j : Fin 6, U (eVec j) b * x j) * ξ d =
        ξ d * (∑ i : Fin 6, U (eVec i) a * x i) *
        (∑ j : Fin 6, U (eVec j) b * x j) := by ring
    rw [h2', h3', h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hterm]
  have hcomm3 : ∀ (M : Fin N → Fin N → Fin N → Fin 6 → Fin 6 → ℝ),
      ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, ∑ i : Fin 6, ∑ j : Fin 6, M a b d i j =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, M a b d i j := by
    intro M
    have hs1 : ∀ (K : Fin N → Fin 6 → Fin 6 → ℝ),
        ∑ d : Fin N, ∑ i : Fin 6, ∑ j : Fin 6, K d i j =
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ d : Fin N, K d i j := by
      intro K
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [hs1]
  rw [hcomm3]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [Finset.sum_mul]

private noncomputable def frameApply {N : ℕ} (M : Fin 6 → Euc N) (x : Euc 6) : Euc N :=
  ∑ i : Fin 6, x i • M i

private noncomputable def stiefelInvariant {N : ℕ} (F : MvPolynomial (Fin N) ℝ)
    (L : Fin 6 → Euc N) : ℝ :=
  apolarNormSq (fun x => evalEuc F (frameApply (gsRaw L) x))

private lemma contDiffOn_stiefelInvariant {N : ℕ} (F : MvPolynomial (Fin N) ℝ) :
    ContDiffOn ℝ ∞ (stiefelInvariant F) (indepFrames 6 N) := by
  have heval : ∀ x : Euc 6,
      ContDiffOn ℝ ∞ (fun L : Fin 6 → Euc N => evalEuc F (frameApply (gsRaw L) x))
        (indepFrames 6 N) := by
    intro x
    have hfr : ContDiffOn ℝ ∞ (fun L : Fin 6 → Euc N => frameApply (gsRaw L) x)
        (indepFrames 6 N) :=
      ContDiffOn.sum fun i _ => (contDiffOn_gsRaw i).const_smul (x i)
    exact (contDiff_evalEuc F).comp_contDiffOn hfr
  have hpol : ∀ u v w : Euc 6,
      ContDiffOn ℝ ∞
        (fun L : Fin 6 → Euc N =>
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) u v w)
        (indepFrames 6 N) := fun u v w =>
    (((((((heval (u + v + w)).sub (heval (u + v))).sub (heval (u + w))).sub
      (heval (v + w))).add (heval u)).add (heval v)).add (heval w)).sub (heval 0)
  have hsum : ∀ (s : Finset (Fin 6)),
      ContDiffOn ℝ ∞
        (fun L : Fin 6 → Euc N => ∑ i ∈ s, ∑ j : Fin 6, ∑ l : Fin 6,
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l) ^ 2)
        (indepFrames 6 N) := fun s =>
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ContDiffOn.sum fun l _ => (hpol (eVec i) (eVec j) (eVec l)).pow 2
  exact (hsum Finset.univ).congr fun L _ => by
    simp only [stiefelInvariant, apolarNormSq, apolar, sq]

private lemma fderiv_stiefelInvariant_eq_zero {N : ℕ} {F : MvPolynomial (Fin N) ℝ}
    (hF : IsBoundedHomog 3 N F) {t : ℝ} (ht : 0 < t)
    (U : Euc 6 →ₗᵢ[ℝ] Euc N)
    (hU : ∀ x : Euc 6, evalEuc (hessePoly t) x = evalEuc F (U x)) :
    let L₀ : Fin 6 → Euc N := fun i => U (eVec i)
    L₀ ∈ indepFrames 6 N ∧ stiefelInvariant F L₀ = apolarNormSq (evalEuc (hessePoly t)) ∧
      fderiv ℝ (stiefelInvariant F) L₀ = 0 := by
  intro L₀
  have horth : Orthonormal ℝ L₀ := by
    refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
    · simp [L₀, U.norm_map, eVec]
    · simp [L₀, U.inner_map_map, inner_eVec, hij]
  have hL₀ : L₀ ∈ indepFrames 6 N := horth.linearIndependent
  have hfr_L₀ : ∀ x : Euc 6, frameApply L₀ x = U x := by
    intro x
    simp only [frameApply, L₀, ← map_smul, ← map_sum, sum_smul_eVec]
  have hgs_L₀ : gsRaw L₀ = L₀ := funext fun i => gsRaw_eq_self_of_orthonormal horth i
  have hval : stiefelInvariant F L₀ = apolarNormSq (evalEuc (hessePoly t)) := by
    simp only [stiefelInvariant, hgs_L₀, hfr_L₀, ← hU]
  refine ⟨hL₀, hval, ?_⟩
  ext H
  rw [zero_apply]
  have hnhds : indepFrames 6 N ∈ nhds L₀ := (isOpen_indepFrames 6 N).mem_nhds hL₀
  let V : Fin 6 → Euc N := fun i => fderiv ℝ (fun L => gsRaw L i) L₀ H
  let q : Euc 6 → ℝ := fun x => fderiv ℝ (evalEuc F) (U x) (∑ i : Fin 6, x i • V i)
  have heval_fd : ∀ x : Euc 6,
      HasFDerivAt (fun L : Fin 6 → Euc N => evalEuc F (frameApply (gsRaw L) x))
        ((fderiv ℝ (evalEuc F) (U x)).comp
          (∑ i : Fin 6, x i • fderiv ℝ (fun L => gsRaw L i) L₀)) L₀ := by
    intro x
    have hfr_fd : HasFDerivAt (fun L : Fin 6 → Euc N => frameApply (gsRaw L) x)
        (∑ i : Fin 6, x i • fderiv ℝ (fun L => gsRaw L i) L₀) L₀ :=
      HasFDerivAt.fun_sum fun i _ =>
        (((contDiffOn_gsRaw i).contDiffAt hnhds).differentiableAt
          (by simp)).hasFDerivAt.const_smul (x i)
    have hF_fd : HasFDerivAt (evalEuc F) (fderiv ℝ (evalEuc F) (U x))
        (frameApply (gsRaw L₀) x) := by
      rw [hgs_L₀, hfr_L₀]
      exact ((contDiff_evalEuc F).differentiable (by simp) (U x)).hasFDerivAt
    exact hF_fd.comp L₀ hfr_fd
  have happ_q : ∀ x : Euc 6,
      ((fderiv ℝ (evalEuc F) (U x)).comp
        (∑ i : Fin 6, x i • fderiv ℝ (fun L => gsRaw L i) L₀)) H = q x := by
    intro x
    simp [q, V]
  have hpol_fd : ∀ u v w : Euc 6,
      ∃ T : (Fin 6 → Euc N) →L[ℝ] ℝ,
        HasFDerivAt
          (fun L : Fin 6 → Euc N =>
            polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) u v w) T L₀ ∧
        T H = polar3 q u v w := by
    intro u v w
    refine ⟨_, (((((((heval_fd (u + v + w)).sub (heval_fd (u + v))).sub
      (heval_fd (u + w))).sub (heval_fd (v + w))).add (heval_fd u)).add
      (heval_fd v)).add (heval_fd w)).sub (heval_fd 0), ?_⟩
    simp only [sub_apply, add_apply, happ_q, polar3]
  choose Tpol hTpol hTpol_app using hpol_fd
  have hinv_fd : HasFDerivAt (stiefelInvariant F)
      (∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        (2 * polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l)) •
          Tpol (eVec i) (eVec j) (eVec l)) L₀ := by
    change HasFDerivAt
      (fun L : Fin 6 → Euc N => ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l) *
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l))
      _ L₀
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      HasFDerivAt.fun_sum fun l _ => ?_
    have hd := (hTpol (eVec i) (eVec j) (eVec l)).pow 2
    have h0 : polar3 (fun x => evalEuc F (frameApply (gsRaw L₀) x))
        (eVec i) (eVec j) (eVec l) =
        polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l) := by
      simp only [hgs_L₀, hfr_L₀, ← hU]
    rw [h0] at hd
    have h1 : HasFDerivAt
        (fun L : Fin 6 → Euc N =>
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l) *
            polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l))
        ((2 * polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l)) •
          Tpol (eVec i) (eVec j) (eVec l)) L₀ := by
      simpa only [sq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
        smul_smul] using hd
    exact h1
  rw [hinv_fd.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, hTpol_app]
  have h2ap : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
      2 * polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l) *
        polar3 q (eVec i) (eVec j) (eVec l) =
      2 * apolar (evalEuc (hessePoly t)) q := by
    simp only [apolar, Finset.mul_sum, mul_assoc]
  rw [h2ap]
  let A : Fin 6 → Fin 6 → ℝ := fun j i => @inner ℝ (Euc N) _ (V i) (L₀ j)
  have hskew : ∀ i j : Fin 6, A i j + A j i = 0 := fun i j => by
    have hs := gsRaw_fderiv_skew horth H j i
    simpa [A, V, real_inner_comm] using hs
  let W : Fin 6 → Euc N := fun i => V i - ∑ j : Fin 6, A j i • L₀ j
  have hW_orth : ∀ i j : Fin 6, @inner ℝ (Euc N) _ (W i) (L₀ j) = 0 := by
    intro i j
    simp only [W, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
    have hsum : ∑ m : Fin 6, A m i * @inner ℝ (Euc N) _ (L₀ m) (L₀ j) = A j i := by
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, horth.1 j, one_pow, mul_one]
      · intro m _ hmj; rw [horth.2 hmj, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, sub_self]
  let ξ : Fin N → Euc N := fun k =>
    eVec k - ∑ j : Fin 6, @inner ℝ (Euc N) _ (eVec k) (L₀ j) • L₀ j
  have hξ_orth : ∀ (k : Fin N) (x : Euc 6), @inner ℝ (Euc N) _ (U x) (ξ k) = 0 := by
    intro k x
    have hbasis : ∀ m : Fin 6, @inner ℝ (Euc N) _ (L₀ m) (ξ k) = 0 := by
      intro m
      simp only [ξ, inner_sub_right, inner_sum, inner_smul_right]
      have hsum : ∑ j : Fin 6,
          @inner ℝ (Euc N) _ (eVec k) (L₀ j) * @inner ℝ (Euc N) _ (L₀ m) (L₀ j) =
          @inner ℝ (Euc N) _ (L₀ m) (eVec k) := by
        rw [Finset.sum_eq_single m]
        · rw [real_inner_self_eq_norm_sq, horth.1 m, one_pow, mul_one, real_inner_comm]
        · intro j _ hjm; rw [horth.2 hjm.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, sub_self]
    rw [← hfr_L₀ x]
    simp only [frameApply, sum_inner, inner_smul_left, RCLike.conj_to_real, hbasis,
      mul_zero, Finset.sum_const_zero]
  have hW_expand : ∀ i : Fin 6, W i = ∑ k : Fin N, (W i k) • ξ k := by
    intro i
    simp only [ξ, smul_sub, Finset.sum_sub_distrib, sum_smul_eVec]
    have hzero : ∑ k : Fin N, W i k •
        ∑ j : Fin 6, @inner ℝ (Euc N) _ (eVec k) (L₀ j) • L₀ j = 0 := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsc : ∑ k : Fin N, W i k • (@inner ℝ (Euc N) _ (eVec k) (L₀ j) • L₀ j) =
          (@inner ℝ (Euc N) _ (W i) (L₀ j)) • L₀ j := by
        simp_rw [smul_smul, ← Finset.sum_smul]
        congr 1
        simp [eVec, PiLp.inner_apply, mul_comm]
      rw [hsc, hW_orth i j, zero_smul]
    rw [hzero, sub_zero]
  let ℓ : Fin N → (Euc 6 →ₗ[ℝ] ℝ) := fun k =>
    { toFun := fun x => ∑ i : Fin 6, x i * W i k
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          Finset.mul_sum] }
  let Q : Fin N → Euc 6 → ℝ := fun k x => fderiv ℝ (evalEuc F) (U x) (ξ k)
  have hf_fderiv : ∀ (x v : Euc 6),
      fderiv ℝ (evalEuc (hessePoly t)) x v = fderiv ℝ (evalEuc F) (U x) (U v) := by
    intro x v
    have hd : HasFDerivAt (evalEuc (hessePoly t))
        ((fderiv ℝ (evalEuc F) (U x)).comp U.toContinuousLinearMap) x := by
      have hfeq : evalEuc (hessePoly t) = (evalEuc F) ∘ U.toContinuousLinearMap :=
        funext hU
      rw [hfeq]
      exact ((contDiff_evalEuc F).differentiable (by simp) (U x)).hasFDerivAt.comp x
        U.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv]
    rfl
  have hq_split : q = fun x =>
      fderiv ℝ (evalEuc (hessePoly t)) x
        (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j) +
      ∑ k : Fin N, ℓ k x * Q k x := by
    ext x
    have hV_eq : ∑ i : Fin 6, x i • V i =
        U (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j) +
        ∑ k : Fin N, (ℓ k x) • ξ k := by
      have hVW : ∀ i : Fin 6, V i = (∑ j : Fin 6, A j i • L₀ j) + W i := fun i => by
        simp [W]
      simp_rw [hVW, smul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [L₀, map_sum, map_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congr_arg (· • U (eVec j)) (mul_comm (x i) (A j i))
      · calc
          ∑ i : Fin 6, x i • W i
              = ∑ i : Fin 6, ∑ k : Fin N, (x i * W i k) • ξ k :=
                Finset.sum_congr rfl fun i _ => by
                  conv_lhs => rw [hW_expand i]
                  rw [Finset.smul_sum]
                  exact Finset.sum_congr rfl fun k _ => smul_smul (x i) (W i k) (ξ k)
          _ = ∑ k : Fin N, (ℓ k x) • ξ k := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ => (Finset.sum_smul ..).symm
    change fderiv ℝ (evalEuc F) (U x) (∑ i : Fin 6, x i • V i) = _
    rw [hV_eq, map_add, ← hf_fderiv]
    refine congr_arg _ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨u, hu_ns, hplus, hminus⟩ := exists_hesse_extremal_orbit ht
  have hQ_inv : ∀ (k : Fin N) (x : Euc 6), Q k (omegaRot x) = Q k x := by
    intro k
    refine quadFn_omegaRot_eq_of_orbit_zero (isQuadFn_fderiv_comp hF.1 U (ξ k))
      hu_ns (fun a b => ?_) (fun a b => ?_)
    · have hp := hplus a b
      exact normal_fderiv_zero_at_max hF
        (by rw [U.norm_map, hp.1]) (by rw [← hU, hp.2]) (hξ_orth k _)
    · have hm := hminus a b
      exact normal_fderiv_zero_at_max hF
        (by rw [U.norm_map, hm.1]) (by rw [← hU, hm.2]) (hξ_orth k _)
  rw [hq_split, apolar_add_right,
    apolar_skew_deriv_zero (isCubicFn_evalEuc (isHomogeneous_hessePoly t))
      ((contDiff_evalEuc (hessePoly t)).differentiable (by simp)) A hskew,
    zero_add, apolar_sum_right,
    Finset.sum_eq_zero fun k _ =>
      apolar_hesse_mul_omegaInv_zero t (ℓ k) (isQuadFn_fderiv_comp hF.1 U (ξ k))
        (hQ_inv k),
    mul_zero]

/-! ### Section 7. Exact apolar norm variation and main non-existence theorem (`n ≥ 6`) -/

private lemma apolarNormSq_hessePoly {t : ℝ} :
    apolarNormSq (evalEuc (hessePoly t)) = 648 * (18 + t ^ 2) / (t ^ 2 + 3 * t + 9) := by
  have hdelta : ∀ (u v : Fin 6), eVec u v = if u = v then (1 : ℝ) else 0 := fun u v => by
    rw [eVec_apply]; by_cases h : u = v <;> simp [h, Ne.symm]
  have hne0 : ∀ {u v : Fin 6}, u ≠ v → eVec u v = 0 := fun h => by
    rw [eVec_apply, if_neg h.symm]
  have heq1 : ∀ (u : Fin 6), eVec u u = 1 := fun u => by rw [eVec_apply, if_pos rfl]
  have hsum_delta : ∀ u : Fin 6, ∑ i : Fin 6, eVec i u = 1 := fun u => by
    simp_rw [hdelta]; simp
  have hsum_sq_pair : ∀ (a b : Fin 6), a ≠ b →
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 =
        144 := by
    intro a b hab
    have hval : ∀ i j l : Fin 6,
        polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 =
          36 * (eVec i a * eVec j a * eVec l a + eVec i a * eVec j b * eVec l b +
                eVec i b * eVec j a * eVec l b + eVec i b * eVec j b * eVec l a) := by
      intro i j l
      have hsub : polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
          (eVec i) (eVec j) (eVec l) =
          polar3 (fun x : Euc 6 => x a * x a * x a) (eVec i) (eVec j) (eVec l) -
          3 * polar3 (fun x : Euc 6 => x a * x b * x b) (eVec i) (eVec j) (eVec l) := by
        simp only [polar3]; ring
      rw [hsub, polar3_monomial, polar3_monomial]
      by_cases hia : i = a
      · rw [hia, heq1 a, hne0 hab]
        by_cases hja : j = a
        · rw [hja, heq1 a, hne0 hab]
          by_cases hla : l = a
          · rw [hla, heq1 a, hne0 hab]; norm_num
          · rw [hne0 hla]
            by_cases hlb : l = b
            · rw [hlb, heq1 b]; norm_num
            · rw [hne0 hlb]; norm_num
        · rw [hne0 hja]
          by_cases hjb : j = b
          · rw [hjb, heq1 b]
            by_cases hla : l = a
            · rw [hla, heq1 a, hne0 hab]; norm_num
            · rw [hne0 hla]
              by_cases hlb : l = b
              · rw [hlb, heq1 b]; norm_num
              · rw [hne0 hlb]; norm_num
          · rw [hne0 hjb]; norm_num
      · rw [hne0 hia]
        by_cases hib : i = b
        · rw [hib, heq1 b]
          by_cases hja : j = a
          · rw [hja, heq1 a, hne0 hab]
            by_cases hlb : l = b
            · rw [hlb, heq1 b, hne0 hab.symm]; norm_num
            · rw [hne0 hlb]; norm_num
          · rw [hne0 hja]
            by_cases hjb : j = b
            · rw [hjb, heq1 b]
              by_cases hla : l = a
              · rw [hla, heq1 a, hne0 hab]; norm_num
              · rw [hne0 hla]; norm_num
            · rw [hne0 hjb]; norm_num
        · rw [hne0 hib]; norm_num
    have hone : ∀ (p q r : Fin 6),
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r = 1 :=
      fun p q r => by
        have h1 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
            (∑ i : Fin 6, eVec i p) * (∑ j : Fin 6, eVec j q) * (∑ l : Fin 6, eVec l r) := by
          have ha : ∀ i j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
              (eVec i p * eVec j q) * (∑ l : Fin 6, eVec l r) := fun _ _ =>
            (Finset.mul_sum ..).symm
          have hb : ∀ i : Fin 6, ∑ j : Fin 6, eVec i p * eVec j q =
              eVec i p * (∑ j : Fin 6, eVec j q) := fun _ => (Finset.mul_sum ..).symm
          simp_rw [ha, ← Finset.sum_mul, hb, ← Finset.sum_mul]
        rw [h1, hsum_delta, hsum_delta, hsum_delta]; ring
    simp_rw [hval, ← Finset.mul_sum, Finset.sum_add_distrib, hone]; norm_num
  have hpair_zero : ∀ (a b i j l : Fin 6),
      (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) ∨ (l ≠ a ∧ l ≠ b) →
        polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2) (eVec i) (eVec j) (eVec l) = 0 := by
    intro a b i j l hmiss
    have hsub : polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
        (eVec i) (eVec j) (eVec l) =
        polar3 (fun x : Euc 6 => x a * x a * x a) (eVec i) (eVec j) (eVec l) -
        3 * polar3 (fun x : Euc 6 => x a * x b * x b) (eVec i) (eVec j) (eVec l) := by
      simp only [polar3]; ring
    rw [hsub, polar3_monomial, polar3_monomial]
    rcases hmiss with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [hne0 h1, hne0 h2]; ring)
  have hap11 : apolar (evalEuc hesseP1) (evalEuc hesseP1) = 432 := by
    have hpt : ∀ i j l : Fin 6,
        polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) *
          polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) =
          polar3 (fun x : Euc 6 => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 +
          polar3 (fun x : Euc 6 => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 +
          polar3 (fun x : Euc 6 => x 4 ^ 3 - 3 * x 4 * x 5 ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 := by
      intro i j l
      set u0 := polar3 (fun x : Euc 6 => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (eVec i) (eVec j) (eVec l)
      set u1 := polar3 (fun x : Euc 6 => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2) (eVec i) (eVec j) (eVec l)
      set u2 := polar3 (fun x : Euc 6 => x 4 ^ 3 - 3 * x 4 * x 5 ^ 2) (eVec i) (eVec j) (eVec l)
      have hsp : polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) = u0 + u1 + u2 := by
        simp only [u0, u1, u2, polar3, evalEuc, hesseP1, map_add, map_sub, map_mul, map_pow,
          MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
      have h01 : u0 * u1 = 0 := by
        by_cases h : i = 0 ∨ i = 1
        · have hz : u1 = 0 := hpair_zero 2 3 i j l (Or.inl (by rcases h with rfl | rfl <;> omega))
          rw [hz, mul_zero]
        · have hz : u0 = 0 := hpair_zero 0 1 i j l (Or.inl ⟨fun e => h (Or.inl e),
            fun e => h (Or.inr e)⟩)
          rw [hz, zero_mul]
      have h02 : u0 * u2 = 0 := by
        by_cases h : i = 0 ∨ i = 1
        · have hz : u2 = 0 := hpair_zero 4 5 i j l (Or.inl (by rcases h with rfl | rfl <;> omega))
          rw [hz, mul_zero]
        · have hz : u0 = 0 := hpair_zero 0 1 i j l (Or.inl ⟨fun e => h (Or.inl e),
            fun e => h (Or.inr e)⟩)
          rw [hz, zero_mul]
      have h12 : u1 * u2 = 0 := by
        by_cases h : i = 2 ∨ i = 3
        · have hz : u2 = 0 := hpair_zero 4 5 i j l (Or.inl (by rcases h with rfl | rfl <;> omega))
          rw [hz, mul_zero]
        · have hz : u1 = 0 := hpair_zero 2 3 i j l (Or.inl ⟨fun e => h (Or.inl e),
            fun e => h (Or.inr e)⟩)
          rw [hz, zero_mul]
      rw [hsp]
      linear_combination 2 * h01 + 2 * h02 + 2 * h12
    simp_rw [apolar, hpt, Finset.sum_add_distrib]
    rw [hsum_sq_pair 0 1 (by omega), hsum_sq_pair 2 3 (by omega), hsum_sq_pair 4 5 (by omega)]
    norm_num
  have hmon_sq : ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c → ∀ (i j l : Fin 6),
      polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) ^ 2 =
        polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) := by
    intro a b c hab hac hbc i j l
    have h01 : ∀ (u v : Fin 6), eVec u v = 0 ∨ eVec u v = 1 := fun u v => by
      rw [eVec_apply]; split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hval : polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 ∨
        polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 1 := by
      rw [polar3_monomial]
      by_cases hia : i = a
      · rw [hia, heq1 a, hne0 hab, hne0 hac]
        by_cases hjb : j = b
        · rw [hjb, heq1 b, hne0 hbc]
          rcases h01 l c with h | h <;> rw [h] <;> norm_num
        · rw [hne0 hjb]
          by_cases hjc : j = c
          · rw [hjc, heq1 c]
            rcases h01 l b with h | h <;> rw [h] <;> norm_num
          · rw [hne0 hjc]; norm_num
      · rw [hne0 hia]
        by_cases hib : i = b
        · rw [hib, heq1 b, hne0 hbc]
          by_cases hja : j = a
          · rw [hja, heq1 a, hne0 hac]
            rcases h01 l c with h | h <;> rw [h] <;> norm_num
          · rw [hne0 hja]
            by_cases hjc : j = c
            · rw [hjc, heq1 c]
              rcases h01 l a with h | h <;> rw [h] <;> norm_num
            · rw [hne0 hjc]; norm_num
        · rw [hne0 hib]
          by_cases hic : i = c
          · rw [hic, heq1 c]
            by_cases hja : j = a
            · rw [hja, heq1 a, hne0 hab]
              rcases h01 l b with h | h <;> rw [h] <;> norm_num
            · rw [hne0 hja]
              by_cases hjb : j = b
              · rw [hjb, heq1 b]
                rcases h01 l a with h | h <;> rw [h] <;> norm_num
              · rw [hne0 hjb]; norm_num
          · rw [hne0 hic]; norm_num
    rcases hval with h | h <;> rw [h] <;> norm_num
  have hmon_miss : ∀ (a b c i j l : Fin 6),
      i ≠ a → j ≠ a → l ≠ a →
        polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 := by
    intro a b c i j l hi hj hl
    rw [polar3_monomial, hne0 hi, hne0 hj, hne0 hl]; ring
  have hmon_only : ∀ (a b c i j l : Fin 6),
      polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) ≠ 0 →
        (i = a ∨ j = a ∨ l = a) := by
    intro a b c i j l hnz
    by_contra hall
    exact hnz (hmon_miss a b c i j l (fun h => hall (Or.inl h))
      (fun h => hall (Or.inr (Or.inl h))) (fun h => hall (Or.inr (Or.inr h))))
  have hsupp2 : ∀ i j l : Fin 6,
      ¬(i.1 / 2 ≠ j.1 / 2 ∧ i.1 / 2 ≠ l.1 / 2 ∧ j.1 / 2 ≠ l.1 / 2) →
        polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) = 0 := by
    intro i j l hnd
    have hmon0 : ∀ (a b c : Fin 6),
        a.1 / 2 ≠ b.1 / 2 → a.1 / 2 ≠ c.1 / 2 → b.1 / 2 ≠ c.1 / 2 →
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 := by
      intro a b c hab hac hbc
      have hterm0 : ∀ (u v w : Fin 6),
          u.1 / 2 ≠ v.1 / 2 → u.1 / 2 ≠ w.1 / 2 → v.1 / 2 ≠ w.1 / 2 →
            eVec i u * eVec j v * eVec l w = 0 := by
        intro u v w huv huw hvw
        by_cases h1 : i = u
        · by_cases h2 : j = v
          · by_cases h3 : l = w
            · exfalso; apply hnd; subst h1 h2 h3; exact ⟨huv, huw, hvw⟩
            · rw [hne0 h3, mul_zero]
          · rw [hne0 h2, mul_zero, zero_mul]
        · rw [hne0 h1, zero_mul, zero_mul]
      have hperm : polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) =
          eVec i a * eVec j b * eVec l c + eVec i a * eVec j c * eVec l b +
          eVec i b * eVec j a * eVec l c + eVec i b * eVec j c * eVec l a +
          eVec i c * eVec j a * eVec l b + eVec i c * eVec j b * eVec l a := by
        rw [polar3_monomial]; ring
      rw [hperm, hterm0 a b c hab hac hbc, hterm0 a c b hac hab hbc.symm,
        hterm0 b a c hab.symm hbc hac, hterm0 b c a hbc hab.symm hac.symm,
        hterm0 c a b hac.symm hbc.symm hab, hterm0 c b a hbc.symm hac.symm hab.symm]
      ring
    have hsp : polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) =
        polar3 (fun x : Euc 6 => x 0 * x 2 * x 4) (eVec i) (eVec j) (eVec l) -
        polar3 (fun x : Euc 6 => x 0 * x 3 * x 5) (eVec i) (eVec j) (eVec l) -
        polar3 (fun x : Euc 6 => x 1 * x 2 * x 5) (eVec i) (eVec j) (eVec l) -
        polar3 (fun x : Euc 6 => x 1 * x 3 * x 4) (eVec i) (eVec j) (eVec l) := by
      simp only [polar3, evalEuc, hesseP2, map_sub, map_mul, MvPolynomial.eval_X]; ring
    rw [hsp, hmon0 0 2 4 (by norm_num) (by norm_num) (by norm_num),
      hmon0 0 3 5 (by norm_num) (by norm_num) (by norm_num),
      hmon0 1 2 5 (by norm_num) (by norm_num) (by norm_num),
      hmon0 1 3 4 (by norm_num) (by norm_num) (by norm_num)]; ring
  have hap22 : apolar (evalEuc hesseP2) (evalEuc hesseP2) = 24 := by
    have hsum_mon : ∀ (a b c : Fin 6),
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 6 := by
      intro a b c
      have hone : ∀ p q r : Fin 6,
          ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
            eVec i p * eVec j q * eVec l r = 1 := fun p q r => by
        have h1 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
            (∑ i : Fin 6, eVec i p) * (∑ j : Fin 6, eVec j q) * (∑ l : Fin 6, eVec l r) := by
          have ha : ∀ i j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
              (eVec i p * eVec j q) * (∑ l : Fin 6, eVec l r) := fun _ _ =>
            (Finset.mul_sum ..).symm
          have hb : ∀ i : Fin 6, ∑ j : Fin 6, eVec i p * eVec j q =
              eVec i p * (∑ j : Fin 6, eVec j q) := fun _ => (Finset.mul_sum ..).symm
          simp_rw [ha, ← Finset.sum_mul, hb, ← Finset.sum_mul]
        rw [h1, hsum_delta, hsum_delta, hsum_delta]; ring
      have hpm : ∀ i j l : Fin 6,
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) =
            eVec i a * eVec j b * eVec l c + eVec i a * eVec j c * eVec l b +
            eVec i b * eVec j a * eVec l c + eVec i b * eVec j c * eVec l a +
            eVec i c * eVec j a * eVec l b + eVec i c * eVec j b * eVec l a :=
        fun i j l => by rw [polar3_monomial]; ring
      simp_rw [hpm, Finset.sum_add_distrib, hone]
      norm_num
    have horth_mon : ∀ (a b c a' b' c' : Fin 6),
        a' ≠ a → a' ≠ b → a' ≠ c → ∀ i j l : Fin 6,
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) *
            polar3 (fun x : Euc 6 => x a' * x b' * x c') (eVec i) (eVec j) (eVec l) = 0 := by
      intro a b c a' b' c' h1 h2 h3 i j l
      by_cases hnz : polar3 (fun x : Euc 6 => x a' * x b' * x c') (eVec i) (eVec j) (eVec l) = 0
      · rw [hnz, mul_zero]
      · have hex := hmon_only a' b' c' i j l hnz
        have hz : polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 := by
          rw [polar3_monomial]
          rcases hex with rfl | rfl | rfl <;> (rw [hne0 h1, hne0 h2, hne0 h3]; ring)
        rw [hz, zero_mul]
    have hpt : ∀ i j l : Fin 6,
        polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) *
          polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) =
          polar3 (fun x : Euc 6 => x 0 * x 2 * x 4) (eVec i) (eVec j) (eVec l) +
          polar3 (fun x : Euc 6 => x 0 * x 3 * x 5) (eVec i) (eVec j) (eVec l) +
          polar3 (fun x : Euc 6 => x 1 * x 2 * x 5) (eVec i) (eVec j) (eVec l) +
          polar3 (fun x : Euc 6 => x 1 * x 3 * x 4) (eVec i) (eVec j) (eVec l) := by
      intro i j l
      set s1 := polar3 (fun x : Euc 6 => x 0 * x 2 * x 4) (eVec i) (eVec j) (eVec l)
      set s2 := polar3 (fun x : Euc 6 => x 0 * x 3 * x 5) (eVec i) (eVec j) (eVec l)
      set s3 := polar3 (fun x : Euc 6 => x 1 * x 2 * x 5) (eVec i) (eVec j) (eVec l)
      set s4 := polar3 (fun x : Euc 6 => x 1 * x 3 * x 4) (eVec i) (eVec j) (eVec l)
      have hsp : polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) = s1 - s2 - s3 - s4 := by
        simp only [s1, s2, s3, s4, polar3, evalEuc, hesseP2, map_sub, map_mul,
          MvPolynomial.eval_X]; ring
      have hq1 : s1 ^ 2 = s1 := hmon_sq 0 2 4 (by omega) (by omega) (by omega) i j l
      have hq2 : s2 ^ 2 = s2 := hmon_sq 0 3 5 (by omega) (by omega) (by omega) i j l
      have hq3 : s3 ^ 2 = s3 := hmon_sq 1 2 5 (by omega) (by omega) (by omega) i j l
      have hq4 : s4 ^ 2 = s4 := hmon_sq 1 3 4 (by omega) (by omega) (by omega) i j l
      have h12 : s1 * s2 = 0 := by
        have h := horth_mon 0 2 4 3 0 5 (by omega) (by omega) (by omega) i j l
        have he : (fun x : Euc 6 => x 3 * x 0 * x 5) = fun x => x 0 * x 3 * x 5 := by
          ext x; ring
        rwa [he] at h
      have h13 : s1 * s3 = 0 := horth_mon 0 2 4 1 2 5 (by omega) (by omega) (by omega) i j l
      have h14 : s1 * s4 = 0 := horth_mon 0 2 4 1 3 4 (by omega) (by omega) (by omega) i j l
      have h23 : s2 * s3 = 0 := horth_mon 0 3 5 1 2 5 (by omega) (by omega) (by omega) i j l
      have h24 : s2 * s4 = 0 := horth_mon 0 3 5 1 3 4 (by omega) (by omega) (by omega) i j l
      have h34 : s3 * s4 = 0 := by
        have h := horth_mon 1 2 5 3 1 4 (by omega) (by omega) (by omega) i j l
        have he : (fun x : Euc 6 => x 3 * x 1 * x 4) = fun x => x 1 * x 3 * x 4 := by
          ext x; ring
        rwa [he] at h
      rw [hsp]
      linear_combination hq1 + hq2 + hq3 + hq4 - 2 * h12 - 2 * h13 - 2 * h14 +
        2 * h23 + 2 * h24 + 2 * h34
    simp_rw [apolar, hpt, Finset.sum_add_distrib]
    rw [hsum_mon 0 2 4, hsum_mon 0 3 5, hsum_mon 1 2 5, hsum_mon 1 3 4]
    norm_num
  have hap12 : apolar (evalEuc hesseP1) (evalEuc hesseP2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hdist : i.1 / 2 ≠ j.1 / 2 ∧ i.1 / 2 ≠ l.1 / 2 ∧ j.1 / 2 ≠ l.1 / 2
    · have hp1z : polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) = 0 := by
        have hne_pair : ∀ (a b : Fin 6), a.1 / 2 = b.1 / 2 →
            polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
              (eVec i) (eVec j) (eVec l) = 0 := by
          intro a b hab
          have hsub : polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
              (eVec i) (eVec j) (eVec l) =
              polar3 (fun x : Euc 6 => x a * x a * x a) (eVec i) (eVec j) (eVec l) -
              3 * polar3 (fun x : Euc 6 => x a * x b * x b) (eVec i) (eVec j) (eVec l) := by
            simp only [polar3]; ring
          have ht0 : ∀ (u v w : Fin 6), u.1 / 2 = v.1 / 2 →
              eVec i u * eVec j v * eVec l w = 0 := fun u v w huv => by
            by_cases h1 : i = u
            · by_cases h2 : j = v
              · exfalso; exact hdist.1 (by rw [h1, h2, huv])
              · rw [hne0 h2, mul_zero, zero_mul]
            · rw [hne0 h1, zero_mul, zero_mul]
          have ht1 : ∀ (u v w : Fin 6), u.1 / 2 = w.1 / 2 →
              eVec i u * eVec j v * eVec l w = 0 := fun u v w huw => by
            by_cases h1 : i = u
            · by_cases h3 : l = w
              · exfalso; exact hdist.2.1 (by rw [h1, h3, huw])
              · rw [hne0 h3, mul_zero]
            · rw [hne0 h1, zero_mul, zero_mul]
          have ht2 : ∀ (u v w : Fin 6), v.1 / 2 = w.1 / 2 →
              eVec i u * eVec j v * eVec l w = 0 := fun u v w hvw => by
            by_cases h2 : j = v
            · by_cases h3 : l = w
              · exfalso; exact hdist.2.2 (by rw [h2, h3, hvw])
              · rw [hne0 h3, mul_zero]
            · rw [hne0 h2, mul_zero, zero_mul]
          have hpm : ∀ (a' b' c' : Fin 6),
              polar3 (fun x : Euc 6 => x a' * x b' * x c') (eVec i) (eVec j) (eVec l) =
                eVec i a' * eVec j b' * eVec l c' + eVec i a' * eVec j c' * eVec l b' +
                eVec i b' * eVec j a' * eVec l c' + eVec i b' * eVec j c' * eVec l a' +
                eVec i c' * eVec j a' * eVec l b' + eVec i c' * eVec j b' * eVec l a' :=
            fun a' b' c' => by rw [polar3_monomial]; ring
          rw [hsub, hpm a a a, hpm a b b, ht0 a a a rfl, ht2 a b b rfl, ht1 b a b rfl,
            ht0 b b a rfl]
          ring
        have hsp : polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) =
            polar3 (fun x : Euc 6 => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (eVec i) (eVec j) (eVec l) +
            polar3 (fun x : Euc 6 => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2) (eVec i) (eVec j) (eVec l) +
            polar3 (fun x : Euc 6 => x 4 ^ 3 - 3 * x 4 * x 5 ^ 2) (eVec i) (eVec j) (eVec l) := by
          simp only [polar3, evalEuc, hesseP1, map_add, map_sub, map_mul, map_pow,
            MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
        rw [hsp, hne_pair 0 1 (by norm_num), hne_pair 2 3 (by norm_num),
          hne_pair 4 5 (by norm_num)]; ring
      rw [hp1z, zero_mul]
    · rw [hsupp2 i j l hdist, mul_zero]
  have hfn : evalEuc (hessePoly t) =
      fun x => hesseScale t * (evalEuc hesseP1 x + (-t) * evalEuc hesseP2 x) := by
    ext x
    simp only [evalEuc, hessePoly, map_mul, map_sub, MvPolynomial.eval_C]; ring
  have hsc_sq : hesseScale t ^ 2 = 27 / (t ^ 2 + 3 * t + 9) := by
    have hden : 0 < t ^ 2 + 3 * t + 9 := by nlinarith
    simp only [hesseScale, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hden.le]
    norm_num
  have hcomb : apolarNormSq (evalEuc (hessePoly t)) =
      hesseScale t ^ 2 * (apolar (evalEuc hesseP1) (evalEuc hesseP1) +
        (-t) * apolar (evalEuc hesseP1) (evalEuc hesseP2) +
        (-t) * apolar (evalEuc hesseP2) (evalEuc hesseP1) +
        t ^ 2 * apolar (evalEuc hesseP2) (evalEuc hesseP2)) := by
    set f1 : Euc 6 → ℝ := evalEuc hesseP1
    set f2 : Euc 6 → ℝ := fun x => (-t) * evalEuc hesseP2 x
    have h0 := apolar_add_right (fun x => f1 x + f2 x) f1 f2
    have h1 := apolar_add_right f1 f1 f2
    have h2 := apolar_add_right f2 f1 f2
    have hc1 := apolar_comm (fun x => f1 x + f2 x) f1
    have hc2 := apolar_comm (fun x => f1 x + f2 x) f2
    rw [apolarNormSq, hfn, apolar_smul_left, apolar_smul_right, h0, hc1, hc2, h1, h2]
    simp only [f1, f2, apolar_smul_left, apolar_smul_right]
    ring
  rw [hcomb, apolar_comm (evalEuc hesseP2) (evalEuc hesseP1), hap11, hap12, hap22, hsc_sq]
  ring

private lemma not_exists_universal_cubic_six :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin 6) ℝ, IsBoundedHomog 3 6 f →
          ∃ U : Euc 6 →ₗᵢ[ℝ] Euc N,
            ∀ x : Euc 6, evalEuc f x = evalEuc F (U x) := by
  rintro ⟨N, F, hF, huniv⟩
  let e : (Fin 6 → Euc N) ≃L[ℝ] Euc (6 * N) := frameEquiv 6 N
  set Ω : Set (Euc (6 * N)) := e.symm ⁻¹' indepFrames 6 N
  have hΩ : IsOpen Ω := (isOpen_indepFrames 6 N).preimage e.symm.continuous
  let g : Euc (6 * N) → ℝ := fun z => stiefelInvariant F (e.symm z)
  have hg : ContDiffOn ℝ ∞ g Ω :=
    (contDiffOn_stiefelInvariant F).comp e.symm.contDiff.contDiffOn (fun _ hz => hz)
  let ι : ℝ → ℝ := fun t => 648 * (18 + t ^ 2) / (t ^ 2 + 3 * t + 9)
  have hsub_crit : ι '' Icc (30 : ℝ) 39 ⊆
      g '' {z : Euc (6 * N) | z ∈ Ω ∧ fderiv ℝ g z = 0} := by
    rintro _ ⟨t, ⟨ht_lo, _⟩, rfl⟩
    obtain ⟨U, hU⟩ := huniv (hessePoly t) (isBoundedHomog_hessePoly ht_lo)
    let L₀ : Fin 6 → Euc N := fun i => U (eVec i)
    obtain ⟨hL₀, hval, hfd0⟩ :=
      fderiv_stiefelInvariant_eq_zero hF (by linarith : (0 : ℝ) < t) U hU
    refine ⟨e L₀, ⟨?_, ?_⟩, ?_⟩
    · change e.symm (e L₀) ∈ indepFrames 6 N
      rw [e.symm_apply_apply]; exact hL₀
    · have hd_st : DifferentiableAt ℝ (stiefelInvariant F) (e.symm (e L₀)) := by
        rw [e.symm_apply_apply]
        exact ((contDiffOn_stiefelInvariant F).contDiffAt
          ((isOpen_indepFrames 6 N).mem_nhds hL₀)).differentiableAt (by simp)
      change fderiv ℝ (stiefelInvariant F ∘ e.symm) (e L₀) = 0
      rw [fderiv_comp (e L₀) hd_st e.symm.differentiableAt, e.symm_apply_apply,
        hfd0, ContinuousLinearMap.zero_comp]
    · change stiefelInvariant F (e.symm (e L₀)) = ι t
      rw [e.symm_apply_apply, hval, apolarNormSq_hessePoly]
  have hι_cont : ContinuousOn ι (Icc (30 : ℝ) 39) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ⟨ht, _⟩
    exact (by nlinarith : (0 : ℝ) < t ^ 2 + 3 * t + 9).ne'
  have hι_lt : ι 30 < ι 39 := by
    simp only [ι]; norm_num
  have hIcc : Icc (ι 30) (ι 39) ⊆ ι '' Icc (30 : ℝ) 39 :=
    intermediate_value_Icc (by norm_num) hι_cont
  have hnull : volume (Icc (ι 30) (ι 39)) = 0 :=
    measure_mono_null (hIcc.trans hsub_crit) (morse_sard_real (6 * N) hΩ hg)
  rw [Real.volume_Icc] at hnull
  have hpos : (0 : ENNReal) < ENNReal.ofReal (ι 39 - ι 30) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos.ne' hnull

private lemma not_exists_universal_cubic_ge_six {n : ℕ} (hn : 6 ≤ n) :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
          ∃ U : Euc n →ₗᵢ[ℝ] Euc N,
            ∀ x : Euc n, evalEuc f x = evalEuc F (U x) := by
  rintro ⟨N, F, hF, huniv⟩
  apply not_exists_universal_cubic_six
  refine ⟨N, F, hF, fun f hf => ?_⟩
  let incl : Fin 6 → Fin n := Fin.castLE hn
  let fExt : MvPolynomial (Fin n) ℝ := MvPolynomial.rename incl f
  have hfExt_eval : ∀ y : Euc n,
      evalEuc fExt y = evalEuc f ((WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i => y (incl i)) := by
    intro y
    simp only [fExt, evalEuc, MvPolynomial.eval_rename]
    rfl
  have hfExt : IsBoundedHomog 3 n fExt := by
    refine ⟨hf.1.rename_isHomogeneous (f := incl), fun y hy => ?_⟩
    change |evalEuc fExt y| ≤ 1
    rw [hfExt_eval y]
    set x : Euc 6 := (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i => y (incl i)
    have hx_le : ‖x‖ ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hinj : Function.Injective incl := Fin.castLE_injective hn
        calc
          ∑ i : Fin 6, ‖x i‖ ^ 2 = ∑ i ∈ Finset.univ.map ⟨incl, hinj⟩, ‖y i‖ ^ 2 := by
            rw [Finset.sum_map]; rfl
          _ ≤ ∑ i : Fin n, ‖y i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => sq_nonneg _
      rw [hy, one_pow] at hsq
      exact le_of_sq_le_sq (by linarith) zero_le_one
    by_cases hx0 : ‖x‖ = 0
    · have hxz : x = 0 := norm_eq_zero.mp hx0
      have h0 : evalEuc f 0 = 0 := by
        simpa using evalEuc_smul hf.1 0 (0 : Euc 6)
      rw [hxz, h0, abs_zero]; exact zero_le_one
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      set u : Euc 6 := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
      have heq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      rw [heq, evalEuc_smul hf.1, abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le 3)]
      have hpow : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ hx_pos.le hx_le
      calc
        ‖x‖ ^ 3 * |evalEuc f u| ≤ 1 * 1 :=
          mul_le_mul hpow (hf.2 u hu) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  obtain ⟨U, hU⟩ := huniv fExt hfExt
  let embLin : Euc 6 →ₗ[ℝ] Euc n :=
    { toFun := fun x => ∑ i : Fin 6, x i • eVec (incl i)
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  have hinj : Function.Injective incl := Fin.castLE_injective hn
  have hemb_incl : ∀ (x : Euc 6) (i : Fin 6), embLin x (incl i) = x i := by
    intro x i
    simp [embLin, eVec_apply, hinj.eq_iff]
  let emb : Euc 6 →ₗᵢ[ℝ] Euc n :=
    { toLinearMap := embLin
      norm_map' := fun x => by
        have hsq : ‖embLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hout : ∀ j : Fin n, j ∉ Finset.univ.map ⟨incl, hinj⟩ → embLin x j = 0 := by
            intro j hj
            simp only [Finset.mem_map, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, not_exists] at hj
            simp only [embLin, LinearMap.coe_mk, AddHom.coe_mk, euc_sum_apply,
              PiLp.smul_apply, smul_eq_mul, eVec_apply]
            exact Finset.sum_eq_zero fun i _ => by rw [if_neg (Ne.symm (hj i)), mul_zero]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨incl, hinj⟩))
            (fun j _ hj => by simp [hout j hj]), Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ => by simp [hemb_incl]
        exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq }
  refine ⟨U.comp emb, fun x => ?_⟩
  have h := hU (emb x)
  rw [hfExt_eval] at h
  have hback : ((WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i => emb x (incl i)) = x := by
    ext i; exact hemb_incl x i
  rw [hback] at h
  exact h

/-- Disproof of MathOverflow question #370517: it is not true that for every `n : ℕ` there
exist `N : ℕ` and `F ∈ B_{3, N}` representing every `f ∈ B_{3, n}` via a linear isometry
`U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ`. -/
private theorem not_main :
    ¬ (∀ n : ℕ, ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i => x i) f =
              MvPolynomial.eval (fun i => (U x) i) F) := by
  intro hall
  exact not_exists_universal_cubic_six (hall 6)


/-! ### Section 8. Affirmative companion theorem for `n ≤ 2` via Cartan's cubic on `Sym₃⁰(ℝ)` -/

private lemma exists_real_cube_root_unit {c : ℝ} (hc : |c| ≤ 1) :
    ∃ a : ℝ, |a| ≤ 1 ∧ a ^ 3 = c := by
  have hcont : ContinuousOn (fun a : ℝ => a ^ 3) (Icc (-1 : ℝ) 1) := by fun_prop
  have hmem : c ∈ Icc ((-1 : ℝ) ^ 3) ((1 : ℝ) ^ 3) := by
    have h := abs_le.mp hc
    constructor <;> linarith
  obtain ⟨a, ⟨ha1, ha2⟩, hac⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  exact ⟨a, abs_le.mpr ⟨ha1, ha2⟩, hac⟩

private noncomputable def cartanCubic : MvPolynomial (Fin 7) ℝ :=
  MvPolynomial.X 0 ^ 3 +
  MvPolynomial.C (3 / 2 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 2 +
  MvPolynomial.C (3 / 2 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.X 3 -
  MvPolynomial.C (3 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 1 -
  MvPolynomial.C (3 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 4 +
  MvPolynomial.C (3 * Real.sqrt 3 / 2) * MvPolynomial.X 1 * MvPolynomial.X 2 *
    MvPolynomial.X 2 -
  MvPolynomial.C (3 * Real.sqrt 3 / 2) * MvPolynomial.X 1 * MvPolynomial.X 3 *
    MvPolynomial.X 3 +
  MvPolynomial.C (3 * Real.sqrt 3) * MvPolynomial.X 2 * MvPolynomial.X 3 *
    MvPolynomial.X 4

private noncomputable def sym3Mat (z : Euc 7) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => 2 * z 0 / Real.sqrt 6
  | 1, 1 => -z 0 / Real.sqrt 6 + z 1 / Real.sqrt 2
  | 2, 2 => -z 0 / Real.sqrt 6 - z 1 / Real.sqrt 2
  | 0, 1 => z 2 / Real.sqrt 2
  | 1, 0 => z 2 / Real.sqrt 2
  | 0, 2 => z 3 / Real.sqrt 2
  | 2, 0 => z 3 / Real.sqrt 2
  | 1, 2 => z 4 / Real.sqrt 2
  | 2, 1 => z 4 / Real.sqrt 2

private lemma isBoundedHomog_cartanCubic : IsBoundedHomog 3 7 cartanCubic := by
  refine ⟨?_, fun z hz => ?_⟩
  · exact (((((((isHomogeneous_X_cube 0).add (isHomogeneous_C_mul3 _ 0 2 2)).add
      (isHomogeneous_C_mul3 _ 0 3 3)).sub (isHomogeneous_C_mul3 _ 0 1 1)).sub
      (isHomogeneous_C_mul3 _ 0 4 4)).add (isHomogeneous_C_mul3 _ 1 2 2)).sub
      (isHomogeneous_C_mul3 _ 1 3 3)).add (isHomogeneous_C_mul3 _ 2 3 4)
  · set M := sym3Mat z
    have hsym : ∀ i j : Fin 3, M i j = M j i := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have htr : ∑ i : Fin 3, M i i = 0 := by
      simp only [Fin.sum_univ_three, M, sym3Mat]; ring
    set S : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2
    have hS_eq : S = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 := by
      set c6 : ℝ := (Real.sqrt 6)⁻¹
      set c2 : ℝ := (Real.sqrt 2)⁻¹
      have hc6 : c6 ^ 2 = 1 / 6 := by
        simp only [c6, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), one_div]
      have hc2 : c2 ^ 2 = 1 / 2 := by
        simp only [c2, inv_pow, hs2, one_div]
      simp only [S, Fin.sum_univ_three, M, sym3Mat, div_eq_mul_inv]
      change (2 * z 0 * c6) ^ 2 + (z 2 * c2) ^ 2 + (z 3 * c2) ^ 2 +
        ((z 2 * c2) ^ 2 + (-z 0 * c6 + z 1 * c2) ^ 2 + (z 4 * c2) ^ 2) +
        ((z 3 * c2) ^ 2 + (z 4 * c2) ^ 2 + (-z 0 * c6 - z 1 * c2) ^ 2) = _
      linear_combination 6 * z 0 ^ 2 * hc6 +
        2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2) * hc2
    have hS_le : S ≤ 1 := by
      have hnorm : ∑ i : Fin 7, z i ^ 2 = 1 := by
        have h := congr_arg (fun r : ℝ => r ^ 2) hz
        simp only [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.norm_eq_abs, sq_abs, one_pow] at h
        exact h
      rw [Fin.sum_univ_seven] at hnorm
      linarith [sq_nonneg (z 5), sq_nonneg (z 6)]
    have htr3 : Real.sqrt 6 *
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, M i j * M j k * M k i) =
        MvPolynomial.eval (fun i => z i) cartanCubic := by
      set c6 : ℝ := (Real.sqrt 6)⁻¹
      set c2 : ℝ := (Real.sqrt 2)⁻¹
      have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hr1 : Real.sqrt 6 * c6 ^ 3 = 1 / 6 := by
        have h1 : Real.sqrt 6 * c6 = 1 := mul_inv_cancel₀ hs6_ne
        have h2 : c6 ^ 2 = 1 / 6 := by
          simp only [c6, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), one_div]
        calc
          Real.sqrt 6 * c6 ^ 3 = (Real.sqrt 6 * c6) * c6 ^ 2 := by ring
          _ = 1 / 6 := by rw [h1, h2, one_mul]
      have hr2 : Real.sqrt 6 * c6 * c2 ^ 2 = 1 / 2 := by
        have h1 : Real.sqrt 6 * c6 = 1 := mul_inv_cancel₀ hs6_ne
        have h2 : c2 ^ 2 = 1 / 2 := by simp only [c2, inv_pow, hs2, one_div]
        rw [h1, h2, one_mul]
      have hr3 : Real.sqrt 6 * c2 ^ 3 = Real.sqrt 3 / 2 := by
        have h1 : Real.sqrt 2 * c2 = 1 := mul_inv_cancel₀ hs2_ne
        have h2 : c2 ^ 2 = 1 / 2 := by simp only [c2, inv_pow, hs2, one_div]
        calc
          Real.sqrt 6 * c2 ^ 3 = Real.sqrt 3 * (Real.sqrt 2 * c2) * c2 ^ 2 := by
            rw [hs6]; ring
          _ = Real.sqrt 3 / 2 := by rw [h1, h2]; ring
      have hdiag : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, M i j * M j k * M k i =
          6 * z 0 ^ 3 * c6 ^ 3 +
          (3 * z 0 * (z 2 ^ 2 + z 3 ^ 2) - 6 * z 0 * (z 1 ^ 2 + z 4 ^ 2)) * c6 * c2 ^ 2 +
          (3 * z 1 * (z 2 ^ 2 - z 3 ^ 2) + 6 * z 2 * z 3 * z 4) * c2 ^ 3 := by
        have h00 : M 0 0 = 2 * z 0 * c6 := rfl
        have h01 : M 0 1 = z 2 * c2 := rfl
        have h02 : M 0 2 = z 3 * c2 := rfl
        have h10 : M 1 0 = z 2 * c2 := rfl
        have h11 : M 1 1 = -z 0 * c6 + z 1 * c2 := rfl
        have h12 : M 1 2 = z 4 * c2 := rfl
        have h20 : M 2 0 = z 3 * c2 := rfl
        have h21 : M 2 1 = z 4 * c2 := rfl
        have h22 : M 2 2 = -z 0 * c6 - z 1 * c2 := rfl
        simp only [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
        ring
      rw [hdiag]
      simp only [cartanCubic, map_add, map_sub, map_mul, map_pow,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      linear_combination
        6 * z 0 ^ 3 * hr1 +
        (3 * z 0 * (z 2 ^ 2 + z 3 ^ 2) - 6 * z 0 * (z 1 ^ 2 + z 4 ^ 2)) * hr2 +
        (3 * z 1 * (z 2 ^ 2 - z 3 ^ 2) + 6 * z 2 * z 3 * z 4) * hr3
    let qf : Euc 3 → ℝ := fun u => ∑ i : Fin 3, ∑ j : Fin 3, M i j * u i * u j
    have hqf_cont : ContinuousOn qf (Metric.sphere (0 : Euc 3) 1) := by
      have hc : Continuous qf := by fun_prop
      exact hc.continuousOn
    have hsp_compact : IsCompact (Metric.sphere (0 : Euc 3) 1) := isCompact_sphere 0 1
    have hsp_ne : (Metric.sphere (0 : Euc 3) 1).Nonempty :=
      ⟨eVec 0, by simp [eVec]⟩
    obtain ⟨v₀, hv₀_sp, hv₀_max⟩ := hsp_compact.exists_isMaxOn hsp_ne hqf_cont
    have hv₀ : ‖v₀‖ = 1 := by simpa using hv₀_sp
    set lam : ℝ := qf v₀
    let mv : Euc 3 → Euc 3 := fun u =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => ∑ j : Fin 3, M i j * u j
    have hmv_inner : ∀ u w : Euc 3,
        @inner ℝ (Euc 3) _ (mv u) w = ∑ i : Fin 3, ∑ j : Fin 3, M i j * u j * w i := by
      intro u w
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mv,
        WithLp.equiv_symm_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have heig : ∀ w : Euc 3, @inner ℝ (Euc 3) _ v₀ w = 0 →
        @inner ℝ (Euc 3) _ (mv v₀) w = 0 := by
      intro w hw
      let φ : ℝ → ℝ := fun s => qf (v₀ + s • w) - lam * ‖v₀ + s • w‖ ^ 2
      have hle : ∀ s : ℝ, φ s ≤ 0 := by
        intro s
        have hpos : 0 < ‖v₀ + s • w‖ := by
          have hsq : ‖v₀ + s • w‖ ^ 2 = 1 + s ^ 2 * ‖w‖ ^ 2 := by
            rw [norm_add_sq_real, hv₀, one_pow, inner_smul_right, hw, mul_zero,
              mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hsq_pos : 0 < ‖v₀ + s • w‖ ^ 2 := by
            rw [hsq]; positivity
          have hrt : 0 < Real.sqrt (‖v₀ + s • w‖ ^ 2) := Real.sqrt_pos.mpr hsq_pos
          rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
        set u : Euc 3 := ‖v₀ + s • w‖⁻¹ • (v₀ + s • w)
        have hu : u ∈ Metric.sphere (0 : Euc 3) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv,
            norm_norm, inv_mul_cancel₀ hpos.ne']
        have hqu : qf u ≤ lam := isMaxOn_iff.mp hv₀_max u hu
        have hq_sc : qf u = ‖v₀ + s • w‖⁻¹ ^ 2 * qf (v₀ + s • w) := by
          simp only [qf, u, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hmul := mul_le_mul_of_nonneg_left hqu (sq_nonneg ‖v₀ + s • w‖)
        rw [hq_sc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow,
          one_mul, mul_comm] at hmul
        exact sub_nonpos.mpr hmul
      have hφ_poly : ∀ s : ℝ,
          φ s = 2 * @inner ℝ (Euc 3) _ (mv v₀) w * s + (qf w - lam * ‖w‖ ^ 2) * s ^ 2 := by
        intro s
        have hnsq : ‖v₀ + s • w‖ ^ 2 = 1 + s ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_add_sq_real, hv₀, one_pow, inner_smul_right, hw, mul_zero,
            mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hq_exp : qf (v₀ + s • w) =
            lam + 2 * @inner ℝ (Euc 3) _ (mv v₀) w * s + qf w * s ^ 2 := by
          have hcross : ∑ i : Fin 3, ∑ j : Fin 3, M i j * w i * v₀ j =
              @inner ℝ (Euc 3) _ (mv v₀) w := by
            rw [hmv_inner]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have hcross2 : ∑ i : Fin 3, ∑ j : Fin 3, M i j * v₀ i * w j =
              @inner ℝ (Euc 3) _ (mv v₀) w := by
            rw [← hcross, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hsym j i]; ring
          calc
            qf (v₀ + s • w)
                = lam + s * (∑ i : Fin 3, ∑ j : Fin 3, M i j * v₀ i * w j) +
                  s * (∑ i : Fin 3, ∑ j : Fin 3, M i j * w i * v₀ j) +
                  s ^ 2 * qf w := by
                  simp only [qf, lam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                    Finset.mul_sum]
                  simp only [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    by ring
            _ = _ := by rw [hcross, hcross2]; ring
        simp only [φ, hq_exp, hnsq]; ring
      have hd : HasDerivAt φ (2 * @inner ℝ (Euc 3) _ (mv v₀) w) 0 := by
        have heq : φ = fun s =>
            2 * @inner ℝ (Euc 3) _ (mv v₀) w * s + (qf w - lam * ‖w‖ ^ 2) * s ^ 2 :=
          funext hφ_poly
        rw [heq]
        have h1 : HasDerivAt (fun s : ℝ => 2 * @inner ℝ (Euc 3) _ (mv v₀) w * s)
            (2 * @inner ℝ (Euc 3) _ (mv v₀) w * 1) 0 :=
          (hasDerivAt_id (0 : ℝ)).const_mul _
        have h2 : HasDerivAt (fun s : ℝ => (qf w - lam * ‖w‖ ^ 2) * s ^ 2)
            ((qf w - lam * ‖w‖ ^ 2) * (2 * (0 : ℝ) ^ 1)) 0 :=
          (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
        have hsum_d := h1.fun_add h2
        simpa using hsum_d
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have h0 : φ 0 = 0 := by rw [hφ_poly 0]; ring
      have hseq_pos : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ => one_div _,
           Filter.Eventually.of_forall fun _ => Set.mem_compl_singleton_iff.mpr
             (inv_ne_zero (by positivity))⟩
      have hseq_neg : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by
             have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
               fun _ => one_div _
             simpa using h0.neg,
           Filter.Eventually.of_forall fun _ => Set.mem_compl_singleton_iff.mpr
             (neg_ne_zero.mpr (inv_ne_zero (by positivity)))⟩
      have hle0 : 2 * @inner ℝ (Euc 3) _ (mv v₀) w ≤ 0 :=
        le_of_tendsto (hslope.comp hseq_pos) (Filter.Eventually.of_forall fun n => by
          dsimp only [Function.comp_def]
          simp only [zero_add, smul_eq_mul, h0, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hle _))
      have hge0 : 0 ≤ 2 * @inner ℝ (Euc 3) _ (mv v₀) w :=
        ge_of_tendsto (hslope.comp hseq_neg) (Filter.Eventually.of_forall fun n => by
          dsimp only [Function.comp_def]
          simp only [zero_add, smul_eq_mul, h0, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos
            (inv_nonpos.mpr (neg_nonpos.mpr (by positivity))) (hle _))
      linarith
    have hex_orth : ∃ v₁ : Euc 3, ‖v₁‖ = 1 ∧ @inner ℝ (Euc 3) _ v₀ v₁ = 0 := by
      have hne : ∃ i : Fin 3, eVec i - @inner ℝ (Euc 3) _ v₀ (eVec i) • v₀ ≠ 0 := by
        by_contra hall
        have hz_all : ∀ i : Fin 3, eVec i = v₀ i • v₀ := by
          intro i
          have h0 : eVec i - @inner ℝ (Euc 3) _ v₀ (eVec i) • v₀ = 0 :=
            Classical.not_not.mp fun h => hall ⟨i, h⟩
          have hi : @inner ℝ (Euc 3) _ v₀ (eVec i) = v₀ i := by
            simp [eVec, EuclideanSpace.inner_single_right]
          rw [hi] at h0
          exact sub_eq_zero.mp h0
        have h00' : (1 : ℝ) = v₀ 0 * v₀ 0 := by
          simpa [eVec_apply, PiLp.smul_apply, smul_eq_mul] using
            congr_arg (fun u : Euc 3 => u 0) (hz_all 0)
        have h11' : (1 : ℝ) = v₀ 1 * v₀ 1 := by
          simpa [eVec_apply, PiLp.smul_apply, smul_eq_mul] using
            congr_arg (fun u : Euc 3 => u 1) (hz_all 1)
        have h01' : (0 : ℝ) = v₀ 0 * v₀ 1 := by
          simpa [eVec_apply, PiLp.smul_apply, smul_eq_mul] using
            congr_arg (fun u : Euc 3 => u 1) (hz_all 0)
        nlinarith
      rcases hne with ⟨i, hi⟩
      set w := eVec i - @inner ℝ (Euc 3) _ v₀ (eVec i) • v₀
      refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)], ?_⟩
      rw [inner_smul_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one, sub_self, mul_zero]
    obtain ⟨v₁, hv₁, h01⟩ := hex_orth
    let v₂ : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
      match i with
      | 0 => v₀ 1 * v₁ 2 - v₀ 2 * v₁ 1
      | 1 => v₀ 2 * v₁ 0 - v₀ 0 * v₁ 2
      | 2 => v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0
    have hv₀_sq : v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 = 1 := by
      have h : ∑ i : Fin 3, ‖v₀ i‖ ^ 2 = 1 := by
        have h1 := congr_arg (fun r : ℝ => r ^ 2) hv₀
        rw [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h1
        exact h1
      simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
    have hv₁_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2 = 1 := by
      have h : ∑ i : Fin 3, ‖v₁ i‖ ^ 2 = 1 := by
        have h1 := congr_arg (fun r : ℝ => r ^ 2) hv₁
        rw [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h1
        exact h1
      simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
    have h01_sum : v₀ 0 * v₁ 0 + v₀ 1 * v₁ 1 + v₀ 2 * v₁ 2 = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
        RCLike.conj_to_real] at h01
      linarith
    have hv₂ : ‖v₂‖ = 1 := by
      have hsq : ‖v₂‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, v₂,
          WithLp.equiv_symm_apply]
        calc
          (v₀ 1 * v₁ 2 - v₀ 2 * v₁ 1) ^ 2 + (v₀ 2 * v₁ 0 - v₀ 0 * v₁ 2) ^ 2 +
              (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) ^ 2
              = (v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2) * (v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2) -
                (v₀ 0 * v₁ 0 + v₀ 1 * v₁ 1 + v₀ 2 * v₁ 2) ^ 2 := by ring
          _ = 1 := by rw [hv₀_sq, hv₁_sq, h01_sum]; ring
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v₂])
    have h02 : @inner ℝ (Euc 3) _ v₀ v₂ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
        RCLike.conj_to_real, v₂, WithLp.equiv_symm_apply]; ring
    have h12 : @inner ℝ (Euc 3) _ v₁ v₂ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
        RCLike.conj_to_real, v₂, WithLp.equiv_symm_apply]; ring
    let V : Fin 3 → Euc 3 := ![v₀, v₁, v₂]
    have hV_orth : Orthonormal ℝ V := by
      refine ⟨fun i => by fin_cases i <;> assumption, fun {i j} hij => ?_⟩
      fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim)
      · exact h01
      · exact h02
      · rw [real_inner_comm]; exact h01
      · exact h12
      · rw [real_inner_comm]; exact h02
      · rw [real_inner_comm]; exact h12
    have hV_row : ∀ p q : Fin 3,
        ∑ a : Fin 3, V a p * V a q = if p = q then (1 : ℝ) else 0 := by
      intro p q
      let Rlin : Euc 3 →ₗ[ℝ] Euc 3 :=
        { toFun := fun u => ∑ a : Fin 3, u a • V a
          map_add' := fun u w => by
            simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
              Finset.smul_sum] }
      have hRn : ∀ u : Euc 3, ‖Rlin u‖ = ‖u‖ := by
        intro u
        have hsq : ‖Rlin u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real, Real.norm_eq_abs,
            sq_abs]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · rw [real_inner_self_eq_norm_sq, hV_orth.1 a]; ring
          · intro b _ hba; rw [hV_orth.2 hba]; ring
          · intro h; exact (h (Finset.mem_univ _)).elim
        exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq
      have hRinj : Function.Injective Rlin := fun u w huw => by
        have : ‖Rlin (u - w)‖ = 0 := by rw [map_sub, huw, sub_self, norm_zero]
        rw [hRn] at this
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      let Req : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
        { toLinearEquiv := LinearEquiv.ofBijective Rlin
            ⟨hRinj, LinearMap.injective_iff_surjective.mp hRinj⟩
          norm_map' := hRn }
      have hRe : ∀ a : Fin 3, Req (eVec a) = V a := fun a => by
        change ∑ b : Fin 3, eVec a b • V b = V a
        simp [eVec_apply]
      have h1 : ∀ a : Fin 3, V a p = @inner ℝ (Euc 3) _ (Req.symm (eVec p)) (eVec a) := by
        intro a
        rw [← hRe a, ← Req.inner_map_map (Req.symm (eVec p)) (eVec a),
          Req.apply_symm_apply]
        simp [eVec, EuclideanSpace.inner_single_left]
      have h2 : ∀ a : Fin 3, V a q = @inner ℝ (Euc 3) _ (Req.symm (eVec q)) (eVec a) := by
        intro a
        rw [← hRe a, ← Req.inner_map_map (Req.symm (eVec q)) (eVec a),
          Req.apply_symm_apply]
        simp [eVec, EuclideanSpace.inner_single_left]
      simp_rw [h1, h2]
      have hv : ∀ (u : Euc 3) (a : Fin 3), @inner ℝ (Euc 3) _ u (eVec a) = u a := by
        intro u a; simp [eVec, EuclideanSpace.inner_single_right]
      simp_rw [hv]
      have hip : ∑ a : Fin 3, Req.symm (eVec p) a * Req.symm (eVec q) a =
          @inner ℝ (Euc 3) _ (Req.symm (eVec p)) (Req.symm (eVec q)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hip, Req.symm.inner_map_map, inner_eVec]
    let B : Fin 3 → Fin 3 → ℝ := fun a b => @inner ℝ (Euc 3) _ (mv (V b)) (V a)
    have hB_sym : ∀ a b : Fin 3, B a b = B b a := by
      intro a b
      simp only [B, hmv_inner]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hsym j i]; ring
    have hB00 : B 0 0 = lam := by
      simp only [B, V, Matrix.cons_val_zero, hmv_inner, lam, qf]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hB10 : B 1 0 = 0 := heig v₁ h01
    have hB20 : B 2 0 = 0 := heig v₂ h02
    have hB01 : B 0 1 = 0 := by rw [hB_sym, hB10]
    have hB02 : B 0 2 = 0 := by rw [hB_sym, hB20]
    have hB_tr : B 0 0 + B 1 1 + B 2 2 = 0 := by
      have hsum : ∑ a : Fin 3, B a a = ∑ i : Fin 3, M i i := by
        simp only [B, hmv_inner]
        calc
          ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, M i j * V a j * V a i
              = ∑ i : Fin 3, ∑ j : Fin 3, M i j * (∑ a : Fin 3, V a j * V a i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum, mul_assoc]
          _ = ∑ i : Fin 3, M i i := by simp [hV_row]
      rw [← Fin.sum_univ_three (fun a : Fin 3 => B a a), hsum, htr]
    have hmv_B : ∀ b : Fin 3, mv (V b) = ∑ a : Fin 3, B a b • V a := by
      intro b
      ext p
      simp only [euc_sum_apply, PiLp.smul_apply, smul_eq_mul, B, hmv_inner]
      calc
        (mv (V b)) p = ∑ q : Fin 3, (mv (V b)) q * (if q = p then (1 : ℝ) else 0) := by
          simp
        _ = ∑ q : Fin 3, (mv (V b)) q * (∑ a : Fin 3, V a q * V a p) := by
          simp_rw [hV_row]
        _ = ∑ a : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, M i j * V b j * V a i) * V a p := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mv, WithLp.equiv_symm_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hB_sq : ∑ a : Fin 3, ∑ b : Fin 3, B a b ^ 2 = S := by
      have h1 : ∀ b : Fin 3, ∑ a : Fin 3, B a b ^ 2 =
          @inner ℝ (Euc 3) _ (mv (V b)) (mv (V b)) := by
        intro b
        rw [hmv_B b]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [real_inner_self_eq_norm_sq, hV_orth.1 a]; ring
        · intro c _ hca; rw [hV_orth.2 hca, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_comm]
      simp_rw [h1]
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mv,
        WithLp.equiv_symm_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : ∑ b : Fin 3, (∑ j : Fin 3, M i j * V b j) *
          (∑ k : Fin 3, M i k * V b k) =
          ∑ j : Fin 3, ∑ k : Fin 3, M i j * M i k * (∑ b : Fin 3, V b j * V b k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsub]
      simp [hV_row, sq]
    have hB_cube : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, B a b * B b c * B c a =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, M i j * M j k * M k i := by
      have hM_from_B : ∀ i j : Fin 3, M i j = ∑ a : Fin 3, ∑ b : Fin 3,
          B a b * V a i * V b j := by
        intro i j
        calc
          M i j = ∑ k : Fin 3, M i k * (if k = j then (1 : ℝ) else 0) := by simp
          _ = ∑ k : Fin 3, M i k * (∑ b : Fin 3, V b k * V b j) := by simp_rw [hV_row]
          _ = ∑ b : Fin 3, (mv (V b)) i * V b j := by
            simp only [mv, WithLp.equiv_symm_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ b : Fin 3, (∑ a : Fin 3, B a b * V a i) * V b j := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hmv_B b]; simp
          _ = ∑ a : Fin 3, ∑ b : Fin 3, B a b * V a i * V b j := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
      have hV_col : ∀ a b : Fin 3,
          ∑ i : Fin 3, V a i * V b i = if a = b then (1 : ℝ) else 0 := by
        intro a b
        have hip : ∑ i : Fin 3, V a i * V b i = @inner ℝ (Euc 3) _ (V a) (V b) := by
          simp [PiLp.inner_apply, mul_comm]
        rw [hip]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, real_inner_self_eq_norm_sq, hV_orth.1 a, one_pow]
        · rw [if_neg hab, hV_orth.2 hab]
      have hM2_ij : ∀ i k : Fin 3,
          ∑ j : Fin 3, M i j * M j k =
            ∑ a : Fin 3, ∑ c : Fin 3, (∑ b : Fin 3, B a b * B b c) * V a i * V c k := by
        intro i k
        have hsub : ∀ j : Fin 3, M i j * M j k =
            ∑ a : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3, ∑ b' : Fin 3,
              B a b * B b' c * V a i * V c k * (V b j * V b' j) := by
          intro j
          rw [hM_from_B i j, hM_from_B j k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          calc
            ∑ b : Fin 3, (B a b * V a i * V b j) *
                (∑ b' : Fin 3, ∑ c : Fin 3, B b' c * V b' j * V c k)
                = ∑ b : Fin 3, ∑ c : Fin 3, ∑ b' : Fin 3,
                    B a b * B b' c * V a i * V c k * (V b j * V b' j) :=
                  Finset.sum_congr rfl fun b _ => by
                    rw [Finset.mul_sum, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun c _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun b' _ => by ring
            _ = ∑ c : Fin 3, ∑ b : Fin 3, ∑ b' : Fin 3,
                  B a b * B b' c * V a i * V c k * (V b j * V b' j) := Finset.sum_comm
        simp_rw [hsub]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hV_col]
        simp
      symm
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, M i j * M j k * M k i
            = ∑ i : Fin 3, ∑ k : Fin 3, (∑ j : Fin 3, M i j * M j k) * M k i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => by simp only [Finset.sum_mul]
        _ = ∑ a : Fin 3, ∑ c : Fin 3,
              (∑ b : Fin 3, B a b * B b c) * B c a := by
              simp_rw [hM2_ij]
              have hsub : ∀ i : Fin 3,
                  ∑ k : Fin 3,
                    (∑ a : Fin 3, ∑ c : Fin 3,
                      (∑ b : Fin 3, B a b * B b c) * V a i * V c k) * M k i =
                  ∑ a : Fin 3, ∑ c : Fin 3, ∑ c' : Fin 3,
                    (∑ b : Fin 3, B a b * B b c) * B c c' * (V a i * V c' i) := by
                intro i
                set Sab : Fin 3 → Fin 3 → ℝ := fun a c => ∑ b : Fin 3, B a b * B b c
                have hpt : ∀ k : Fin 3,
                    (∑ a : Fin 3, ∑ c : Fin 3, Sab a c * V a i * V c k) * M k i =
                    ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ c' : Fin 3,
                      Sab a c * B d c' * (V a i * V c' i) * (V c k * V d k) := fun k => by
                  rw [hM_from_B k i, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun c' _ => by ring
                have hsum_pt : ∑ k : Fin 3,
                    (∑ a : Fin 3, ∑ c : Fin 3, Sab a c * V a i * V c k) * M k i =
                    ∑ k : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ c' : Fin 3,
                      Sab a c * B d c' * (V a i * V c' i) * (V c k * V d k) :=
                  Finset.sum_congr rfl fun k _ => hpt k
                rw [hsum_pt, Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                have hcd : ∑ k : Fin 3, ∑ d : Fin 3, ∑ c' : Fin 3,
                    Sab a c * B d c' * (V a i * V c' i) * (V c k * V d k) =
                    ∑ d : Fin 3, ∑ c' : Fin 3,
                      Sab a c * B d c' * (V a i * V c' i) *
                        (∑ k : Fin 3, V c k * V d k) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun c' _ => (Finset.mul_sum ..).symm
                rw [hcd, Finset.sum_eq_single c]
                · exact Finset.sum_congr rfl fun c' _ => by rw [hV_col, if_pos rfl, mul_one]
                · intro d _ hdc
                  exact Finset.sum_eq_zero fun c' _ => by rw [hV_col, if_neg hdc.symm, mul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              simp_rw [hsub]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, hV_col]
              simp
        _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, B a b * B b c * B c a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => by simp only [Finset.sum_mul]
    let d : ℝ := (B 1 1 - B 2 2) / 2
    let b : ℝ := B 1 2
    have hB12 : B 1 2 = b := rfl
    have hB21 : B 2 1 = b := hB_sym 2 1
    have hB11 : B 1 1 = -lam / 2 + d := by
      have hd_def : 2 * d = B 1 1 - B 2 2 := by change 2 * ((B 1 1 - B 2 2) / 2) = _; ring
      linarith [hB00, hB_tr, hd_def]
    have hB22 : B 2 2 = -lam / 2 - d := by
      have hd_def : 2 * d = B 1 1 - B 2 2 := by change 2 * ((B 1 1 - B 2 2) / 2) = _; ring
      linarith [hB00, hB_tr, hd_def]
    have hS_form : (3 / 2) * lam ^ 2 + 2 * (d ^ 2 + b ^ 2) = S := by
      rw [← hB_sq]
      simp only [Fin.sum_univ_three, hB00, hB01, hB02, hB10, hB20, hB11, hB22, hB12, hB21]
      ring
    have hcube_form : ∑ a : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, B a j * B j k * B k a =
        3 * lam * (lam ^ 2 - S / 2) := by
      have hdb : d ^ 2 + b ^ 2 = (S - (3 / 2) * lam ^ 2) / 2 := by linarith [hS_form]
      simp only [Fin.sum_univ_three, hB00, hB01, hB02, hB10, hB20, hB11, hB22, hB12, hB21]
      linear_combination -3 * lam * hdb
    have hS_nn : 0 ≤ S := by rw [hS_eq]; positivity
    have hlam_sq : 3 * lam ^ 2 ≤ 2 * S := by
      have hnn : 0 ≤ d ^ 2 + b ^ 2 := add_nonneg (sq_nonneg d) (sq_nonneg b)
      linarith [hS_form, hnn]
    have hsq_le : (MvPolynomial.eval (fun i => z i) cartanCubic) ^ 2 ≤ 1 := by
      rw [← htr3, ← hB_cube, hcube_form, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      have hpoly : 6 * (3 * lam * (lam ^ 2 - S / 2)) ^ 2 ≤ S ^ 3 := by
        have hfac : S ^ 3 - 6 * (3 * lam * (lam ^ 2 - S / 2)) ^ 2 =
            (2 * S - 3 * lam ^ 2) * (S - 6 * lam ^ 2) ^ 2 / 2 := by ring
        have hnn : 0 ≤ (2 * S - 3 * lam ^ 2) * (S - 6 * lam ^ 2) ^ 2 / 2 :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hlam_sq) (sq_nonneg (S - 6 * lam ^ 2)))
            (by norm_num)
        linarith [hfac, hnn]
      have hS3 : S ^ 3 ≤ 1 := pow_le_one₀ hS_nn hS_le
      exact le_trans hpoly hS3
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at hrt

private lemma binary_cubic_normal_bounds {a b c : ℝ}
    (hbd : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |x ^ 3 + b * x ^ 2 * y + a * x * y ^ 2 + c * y ^ 3| ≤ 1) :
    b = 0 ∧ -3 ≤ a ∧ a ≤ 3 / 2 ∧
      |c| ≤ 3 * Real.sqrt 3 * ((a + 3) / 9) * Real.sqrt (1 - 2 * ((a + 3) / 9)) := by
  have hhom : ∀ x y : ℝ,
      |x ^ 3 + b * x ^ 2 * y + a * x * y ^ 2 + c * y ^ 3| ≤
        (x ^ 2 + y ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) := by
    intro x y
    set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    by_cases hr0 : r = 0
    · have hxy : x ^ 2 + y ^ 2 = 0 := by
        have := congr_arg (fun t => t ^ 2) hr0
        simpa [r, Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)] using this
      have hx : x = 0 := by nlinarith [sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x]
      simp [hx, hy]
    · have hr : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hunit : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by field_simp; linarith
      have h1 := hbd (x / r) (y / r) hunit
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr.le 3)
      have hlhs : r ^ 3 * |(x / r) ^ 3 + b * (x / r) ^ 2 * (y / r) +
          a * (x / r) * (y / r) ^ 2 + c * (y / r) ^ 3| =
          |x ^ 3 + b * x ^ 2 * y + a * x * y ^ 2 + c * y ^ 3| := by
        rw [← abs_of_pos (pow_pos hr 3), ← abs_mul]
        congr 1; field_simp
      rw [hlhs, mul_one] at hmul
      calc
        |x ^ 3 + b * x ^ 2 * y + a * x * y ^ 2 + c * y ^ 3| ≤ r ^ 3 := hmul
        _ = r ^ 2 * r := by ring
        _ = (x ^ 2 + y ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) := by rw [hr2]
  have hline : ∀ t : ℝ,
      1 + b * t + a * t ^ 2 + c * t ^ 3 ≤ (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by
    intro t
    have h := (abs_le.mp (hhom 1 t)).2
    simpa using h
  have hsq_le : ∀ t : ℝ, (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) ≤
      1 + (3 / 2) * t ^ 2 + (1 / 2) * t ^ 4 := by
    intro t
    have hnn : 0 ≤ 1 + (3 / 2) * t ^ 2 + (1 / 2) * t ^ 4 := by positivity
    have hsq : ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤
        (1 + (3 / 2) * t ^ 2 + (1 / 2) * t ^ 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
      have hdiff : (1 + (3 / 2) * t ^ 2 + (1 / 2) * t ^ 4) ^ 2 - (1 + t ^ 2) ^ 3 =
          t ^ 4 * (1 + 2 * t ^ 2 + t ^ 4) / 4 := by ring
      have hpos : 0 ≤ t ^ 4 * (1 + 2 * t ^ 2 + t ^ 4) / 4 := by positivity
      linarith
    exact le_of_sq_le_sq hsq hnn
  have hpoly : ∀ t : ℝ, b * t + (a - 3 / 2) * t ^ 2 + c * t ^ 3 - (1 / 2) * t ^ 4 ≤ 0 :=
    fun t => by linarith [hline t, hsq_le t]
  have hb0 : b = 0 := by
    have hpos : ∀ ε : ℝ, 0 < ε → b + (a - 3 / 2) * ε + c * ε ^ 2 - (1 / 2) * ε ^ 3 ≤ 0 := by
      intro ε hε
      have h := hpoly ε
      have hfac : b * ε + (a - 3 / 2) * ε ^ 2 + c * ε ^ 3 - (1 / 2) * ε ^ 4 =
          ε * (b + (a - 3 / 2) * ε + c * ε ^ 2 - (1 / 2) * ε ^ 3) := by ring
      rw [hfac] at h
      exact nonpos_of_mul_nonpos_right h hε
    have hneg : ∀ ε : ℝ, 0 < ε → 0 ≤ b - (a - 3 / 2) * ε + c * ε ^ 2 + (1 / 2) * ε ^ 3 := by
      intro ε hε
      have h := hpoly (-ε)
      have hfac : b * (-ε) + (a - 3 / 2) * (-ε) ^ 2 + c * (-ε) ^ 3 - (1 / 2) * (-ε) ^ 4 =
          -ε * (b - (a - 3 / 2) * ε + c * ε ^ 2 + (1 / 2) * ε ^ 3) := by ring
      rw [hfac] at h
      nlinarith
    have ht0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ => one_div _
    have hle0 : b ≤ 0 := by
      have hc : Continuous
          (fun ε : ℝ => b + (a - 3 / 2) * ε + c * ε ^ 2 - (1 / 2) * ε ^ 3) := by fun_prop
      have hc0 := (hc.tendsto 0).comp ht0
      have hv0 : b + (a - 3 / 2) * 0 + c * 0 ^ 2 - (1 / 2) * 0 ^ 3 = b := by ring
      rw [hv0] at hc0
      exact le_of_tendsto hc0 (Filter.Eventually.of_forall fun n => hpos _ (by positivity))
    have hge0 : 0 ≤ b := by
      have hc : Continuous
          (fun ε : ℝ => b - (a - 3 / 2) * ε + c * ε ^ 2 + (1 / 2) * ε ^ 3) := by fun_prop
      have hc0 := (hc.tendsto 0).comp ht0
      have hv0 : b - (a - 3 / 2) * 0 + c * 0 ^ 2 + (1 / 2) * 0 ^ 3 = b := by ring
      rw [hv0] at hc0
      exact ge_of_tendsto hc0 (Filter.Eventually.of_forall fun n => hneg _ (by positivity))
    linarith
  have ha_hi : a ≤ 3 / 2 := by
    have hpos : ∀ ε : ℝ, 0 < ε → (a - 3 / 2) + c * ε - (1 / 2) * ε ^ 2 ≤ 0 := by
      intro ε hε
      have h := hpoly ε
      rw [hb0, zero_mul, zero_add] at h
      have hfac : (a - 3 / 2) * ε ^ 2 + c * ε ^ 3 - (1 / 2) * ε ^ 4 =
          ε ^ 2 * ((a - 3 / 2) + c * ε - (1 / 2) * ε ^ 2) := by ring
      rw [hfac] at h
      exact nonpos_of_mul_nonpos_right h (sq_pos_of_pos hε)
    have hc : Continuous (fun ε : ℝ => (a - 3 / 2) + c * ε - (1 / 2) * ε ^ 2) := by fun_prop
    have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ => one_div _
    have hc0 := (hc.tendsto 0).comp ht
    have hv0 : (a - 3 / 2) + c * 0 - (1 / 2) * 0 ^ 2 = a - 3 / 2 := by ring
    rw [hv0] at hc0
    linarith [le_of_tendsto hc0 (Filter.Eventually.of_forall fun n => hpos _ (by positivity))]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu1 : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith
  have hu2 : (-1 / 2 : ℝ) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith
  have hp1 := (abs_le.mp (hbd (-1 / 2) (Real.sqrt 3 / 2) hu1)).2
  have hp2 := (abs_le.mp (hbd (-1 / 2) (-Real.sqrt 3 / 2) hu2)).2
  rw [hb0] at hp1 hp2
  have ha_lo : -3 ≤ a := by nlinarith
  set ρ : ℝ := (a + 3) / 9
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 / 2 := by simp only [ρ]; linarith
  have ha_eq : a = 9 * ρ - 3 := by simp only [ρ]; ring
  refine ⟨hb0, ha_lo, ha_hi, ?_⟩
  rcases eq_or_lt_of_le hρ1 with hρ_eq | hρ_lt
  · have hc0 : c = 0 := by
      have ha32 : a = 3 / 2 := by linarith
      have hpos : ∀ ε : ℝ, 0 < ε → c - (1 / 2) * ε ≤ 0 := by
        intro ε hε
        have h := hpoly ε
        rw [hb0, ha32] at h
        have hfac : 0 * ε + (3 / 2 - 3 / 2) * ε ^ 2 + c * ε ^ 3 - (1 / 2) * ε ^ 4 =
            ε ^ 3 * (c - (1 / 2) * ε) := by ring
        rw [hfac] at h
        exact nonpos_of_mul_nonpos_right h (pow_pos hε 3)
      have hneg : ∀ ε : ℝ, 0 < ε → -c - (1 / 2) * ε ≤ 0 := by
        intro ε hε
        have h := hpoly (-ε)
        rw [hb0, ha32] at h
        have hfac : 0 * (-ε) + (3 / 2 - 3 / 2) * (-ε) ^ 2 + c * (-ε) ^ 3 -
            (1 / 2) * (-ε) ^ 4 = ε ^ 3 * (-c - (1 / 2) * ε) := by ring
        rw [hfac] at h
        exact nonpos_of_mul_nonpos_right h (pow_pos hε 3)
      have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ => one_div _
      have hc_le : c ≤ 0 := by
        have hc' : Continuous (fun ε : ℝ => c - (1 / 2) * ε) := by fun_prop
        have hc0 := (hc'.tendsto 0).comp ht
        have hv0 : c - (1 / 2) * (0 : ℝ) = c := by ring
        rw [hv0] at hc0
        exact le_of_tendsto hc0 (Filter.Eventually.of_forall fun n => hpos _ (by positivity))
      have hc_ge : 0 ≤ c := by
        have hc' : Continuous (fun ε : ℝ => -c - (1 / 2) * ε) := by fun_prop
        have hc0 := (hc'.tendsto 0).comp ht
        have hv0 : -c - (1 / 2) * (0 : ℝ) = -c := by ring
        rw [hv0] at hc0
        linarith [le_of_tendsto hc0
          (Filter.Eventually.of_forall fun n => hneg _ (by positivity))]
      linarith
    rw [hc0, abs_zero]
    positivity
  · set x₀ : ℝ := 3 * ρ - 1
    set y₀ : ℝ := Real.sqrt (3 * (1 - 2 * ρ))
    have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by linarith)
    have hy₀_sq : y₀ ^ 2 = 3 * (1 - 2 * ρ) := Real.sq_sqrt (by linarith)
    have hnsq : x₀ ^ 2 + y₀ ^ 2 = (2 - 3 * ρ) ^ 2 := by
      rw [hy₀_sq]; simp only [x₀]; ring
    have hrhs : (x₀ ^ 2 + y₀ ^ 2) * Real.sqrt (x₀ ^ 2 + y₀ ^ 2) = (2 - 3 * ρ) ^ 3 := by
      rw [hnsq, Real.sqrt_sq (by linarith : 0 ≤ 2 - 3 * ρ)]; ring
    have hbase : (2 - 3 * ρ) ^ 3 - (x₀ ^ 3 + a * x₀ * y₀ ^ 2) =
        9 * ρ * (1 - 2 * ρ) * (3 * (1 - 2 * ρ)) := by
      rw [ha_eq, hy₀_sq]; simp only [x₀]; ring
    have hplus := (abs_le.mp (hhom x₀ y₀)).2
    have hminus := (abs_le.mp (hhom x₀ (-y₀))).2
    rw [neg_sq] at hminus
    rw [hb0, hrhs] at hplus hminus
    have hc_pos : c * y₀ ^ 3 ≤ 9 * ρ * (1 - 2 * ρ) * y₀ ^ 2 := by
      rw [hy₀_sq]
      linarith [hbase, hplus]
    have hc_neg : -c * y₀ ^ 3 ≤ 9 * ρ * (1 - 2 * ρ) * y₀ ^ 2 := by
      have hm : x₀ ^ 3 + 0 * x₀ ^ 2 * (-y₀) + a * x₀ * y₀ ^ 2 + c * (-y₀) ^ 3 =
          x₀ ^ 3 + a * x₀ * y₀ ^ 2 - c * y₀ ^ 3 := by ring
      rw [hm] at hminus
      rw [hy₀_sq]
      linarith [hbase, hminus]
    have habs_y : |c| * y₀ ≤ 9 * ρ * (1 - 2 * ρ) := by
      have h1 : c * y₀ ≤ 9 * ρ * (1 - 2 * ρ) :=
        le_of_mul_le_mul_right (by linarith : c * y₀ * y₀ ^ 2 ≤
          9 * ρ * (1 - 2 * ρ) * y₀ ^ 2) (sq_pos_of_pos hy₀_pos)
      have h2 : -c * y₀ ≤ 9 * ρ * (1 - 2 * ρ) :=
        le_of_mul_le_mul_right (by linarith : -c * y₀ * y₀ ^ 2 ≤
          9 * ρ * (1 - 2 * ρ) * y₀ ^ 2) (sq_pos_of_pos hy₀_pos)
      rcases le_or_gt 0 c with hc0 | hc0
      · rwa [abs_of_nonneg hc0]
      · rw [abs_of_neg hc0]; exact h2
    have hprod : 3 * Real.sqrt 3 * ρ * Real.sqrt (1 - 2 * ρ) * y₀ =
        9 * ρ * (1 - 2 * ρ) := by
      have hy_split : y₀ = Real.sqrt 3 * Real.sqrt (1 - 2 * ρ) :=
        Real.sqrt_mul (by norm_num) (1 - 2 * ρ)
      rw [hy_split]
      have hs12 : Real.sqrt (1 - 2 * ρ) ^ 2 = 1 - 2 * ρ := Real.sq_sqrt (by linarith)
      calc
        3 * Real.sqrt 3 * ρ * Real.sqrt (1 - 2 * ρ) *
            (Real.sqrt 3 * Real.sqrt (1 - 2 * ρ))
            = 3 * ρ * Real.sqrt 3 ^ 2 * Real.sqrt (1 - 2 * ρ) ^ 2 := by ring
        _ = 9 * ρ * (1 - 2 * ρ) := by rw [hs3, hs12]; ring
    exact le_of_mul_le_mul_right (by linarith) hy₀_pos

private lemma exists_universal_cubic_two :
    ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin 2) ℝ, IsBoundedHomog 3 2 f →
        ∃ U : Euc 2 →ₗᵢ[ℝ] Euc N,
          ∀ x : Euc 2, evalEuc f x = evalEuc F (U x) := by
  refine ⟨7, cartanCubic, isBoundedHomog_cartanCubic, fun f hf => ?_⟩
  have hsp_compact : IsCompact (Metric.sphere (0 : Euc 2) 1) := isCompact_sphere 0 1
  have hsp_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨eVec 0, by simp [eVec]⟩
  obtain ⟨u₀', hu₀'_sp, hu₀'_max⟩ := hsp_compact.exists_isMaxOn hsp_ne
    (contDiff_evalEuc f).continuous.abs.continuousOn
  set M : ℝ := |evalEuc f u₀'|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hM1 : M ≤ 1 := hf.2 u₀' (by simpa using hu₀'_sp)
  by_cases hMz : M = 0
  · let lin0 : Euc 2 →ₗ[ℝ] Euc 7 :=
      { toFun := fun x => x 0 • eVec 5 + x 1 • eVec 6
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        map_smul' := fun c x => by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    let U0 : Euc 2 →ₗᵢ[ℝ] Euc 7 :=
      { toLinearMap := lin0
        norm_map' := fun x => by
          have hsq : ∑ i : Fin 7, ‖lin0 x i‖ ^ 2 = ∑ i : Fin 2, ‖x i‖ ^ 2 := by
            have h5 : lin0 x 5 = x 0 := by simp [lin0, eVec_apply]
            have h6 : lin0 x 6 = x 1 := by simp [lin0, eVec_apply]
            have hz : ∀ i : Fin 7, i ≠ 5 → i ≠ 6 → lin0 x i = 0 := fun i h5i h6i => by
              simp [lin0, eVec_apply, h5i, h6i]
            rw [Fin.sum_univ_seven, Fin.sum_univ_two, h5, h6,
              hz 0 (by omega) (by omega), hz 1 (by omega) (by omega),
              hz 2 (by omega) (by omega), hz 3 (by omega) (by omega),
              hz 4 (by omega) (by omega)]
            norm_num
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsq] }
    refine ⟨U0, fun x => ?_⟩
    have hrhs : evalEuc cartanCubic (U0 x) = 0 := by
      simp [U0, lin0, evalEuc, cartanCubic, eVec_apply]
    rw [hrhs]
    by_cases hx0 : x = 0
    · rw [hx0]; simpa using evalEuc_smul hf.1 0 (0 : Euc 2)
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set v : Euc 2 := ‖x‖⁻¹ • x
      have hv : v ∈ Metric.sphere (0 : Euc 2) 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ hn.ne']
      have hfv : |evalEuc f v| ≤ 0 := hMz ▸ hu₀'_max hv
      have hfv0 : evalEuc f v = 0 := abs_eq_zero.mp (le_antisymm hfv (abs_nonneg _))
      have hx_eq : x = ‖x‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hn.ne']
      rw [hx_eq, evalEuc_smul hf.1, hfv0, mul_zero]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
    set u₀ : Euc 2 := if 0 ≤ evalEuc f u₀' then u₀' else -u₀'
    have hu₀ : ‖u₀‖ = 1 := by
      have hn : ‖u₀'‖ = 1 := by simpa using hu₀'_sp
      by_cases h : 0 ≤ evalEuc f u₀' <;> simp [u₀, h, hn]
    have hfu₀ : evalEuc f u₀ = M := by
      by_cases h : 0 ≤ evalEuc f u₀'
      · simp [u₀, h, M, abs_of_nonneg h]
      · have hneg : evalEuc f u₀' < 0 := not_le.mp h
        have hodd : evalEuc f (-u₀') = -evalEuc f u₀' := by
          have h1 := evalEuc_smul hf.1 (-1) u₀'
          rw [neg_one_smul] at h1
          have hp : (-1 : ℝ) ^ 3 = -1 := by norm_num
          rw [hp, neg_one_mul] at h1
          exact h1
        simp [u₀, h, hodd, M, abs_of_neg hneg]
    let u₁ : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-u₀ 1, u₀ 0]
    have hu₀_sq : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
      have h : ∑ i : Fin 2, ‖u₀ i‖ ^ 2 = 1 := by
        have h1 := congr_arg (fun r : ℝ => r ^ 2) hu₀
        rw [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h1
        exact h1
      simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    have hu₁ : ‖u₁‖ = 1 := by
      have hsq : ‖u₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, u₁,
          WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₁])
    have hu_orth : @inner ℝ (Euc 2) _ u₀ u₁ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        RCLike.conj_to_real, u₁, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    obtain ⟨cf, hcf⟩ := isCubicForm_of_homog3 hf.1
    let g : ℝ → ℝ → ℝ := fun s t => evalEuc f (s • u₀ + t • u₁) / M
    have hg_poly : ∃ d₀ b a c : ℝ,
        ∀ s t : ℝ, g s t = d₀ * s ^ 3 + b * s ^ 2 * t + a * s * t ^ 2 + c * t ^ 3 := by
      have hexp : ∀ s t : ℝ, evalEuc f (s • u₀ + t • u₁) =
          ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
            cf i j l * (s * u₀ i + t * u₁ i) * (s * u₀ j + t * u₁ j) *
              (s * u₀ l + t * u₁ l) := fun s t => by
        rw [hcf]; simp [PiLp.add_apply, PiLp.smul_apply]
      refine ⟨(∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l * u₀ i * u₀ j * u₀ l) / M,
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l *
          (u₀ i * u₀ j * u₁ l + u₀ i * u₁ j * u₀ l + u₁ i * u₀ j * u₀ l)) / M,
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l *
          (u₀ i * u₁ j * u₁ l + u₁ i * u₀ j * u₁ l + u₁ i * u₁ j * u₀ l)) / M,
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l * u₁ i * u₁ j * u₁ l) / M,
        fun s t => ?_⟩
      simp only [g, hexp]
      have hnum : ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
          cf i j l * (s * u₀ i + t * u₁ i) * (s * u₀ j + t * u₁ j) *
            (s * u₀ l + t * u₁ l) =
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l * u₀ i * u₀ j * u₀ l) * s ^ 3 +
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l *
            (u₀ i * u₀ j * u₁ l + u₀ i * u₁ j * u₀ l + u₁ i * u₀ j * u₀ l)) *
            (s ^ 2 * t) +
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l *
            (u₀ i * u₁ j * u₁ l + u₁ i * u₀ j * u₁ l + u₁ i * u₁ j * u₀ l)) *
            (s * t ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, cf i j l * u₁ i * u₁ j * u₁ l) *
            t ^ 3 := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hnum]; ring
    obtain ⟨d₀, b, a, c, hg_eq⟩ := hg_poly
    have hd₀ : d₀ = 1 := by
      have h10 := hg_eq 1 0
      simp only [g, one_smul, zero_smul, add_zero, hfu₀, div_self hM_pos.ne',
        one_pow, mul_one, mul_zero, zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 2 ≠ 0), add_zero] at h10
      exact h10.symm
    have hg_bd : ∀ s t : ℝ, s ^ 2 + t ^ 2 = 1 →
        |s ^ 3 + b * s ^ 2 * t + a * s * t ^ 2 + c * t ^ 3| ≤ 1 := by
      intro s t hst
      have heq := hg_eq s t
      rw [hd₀, one_mul] at heq
      rw [← heq]
      have hsp : s • u₀ + t • u₁ ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖s • u₀ + t • u₁‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, hu₀, hu₁, mul_one, mul_one, sq_abs, sq_abs,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real, hu_orth,
            mul_zero, mul_zero, mul_zero, add_zero, hst]
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (s • u₀ + t • u₁)])
      simp only [g, abs_div, abs_of_pos hM_pos]
      exact (div_le_one hM_pos).mpr (hu₀'_max hsp)
    obtain ⟨hb0, ha_lo, ha_hi, hc_bd⟩ := binary_cubic_normal_bounds hg_bd
    set ρ : ℝ := (a + 3) / 9
    have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
    have hρ1 : ρ ≤ 1 / 2 := by simp only [ρ]; linarith
    set cmax : ℝ := 3 * Real.sqrt 3 * ρ * Real.sqrt (1 - 2 * ρ)
    set qcos : ℝ := if cmax = 0 then 0 else c / cmax
    have hqcos_le : |qcos| ≤ 1 := by
      by_cases hcz : cmax = 0
      · simp [qcos, hcz]
      · have hcp : 0 < cmax := lt_of_le_of_ne (by positivity) (Ne.symm hcz)
        simp only [qcos, if_neg hcz, abs_div, abs_of_pos hcp]
        exact (div_le_one hcp).mpr hc_bd
    have hqcos_mul : cmax * qcos = c := by
      by_cases hcz : cmax = 0
      · have hc0 : c = 0 := abs_eq_zero.mp (le_antisymm (hcz ▸ hc_bd) (abs_nonneg c))
        simp [qcos, hcz, hc0]
      · simp [qcos, if_neg hcz, mul_div_cancel₀ c hcz]
    set qsin : ℝ := Real.sqrt (1 - qcos ^ 2)
    have hq_sq : qcos ^ 2 + qsin ^ 2 = 1 := by
      have h1 : qcos ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg qcos) hqcos_le
      simp only [qsin, Real.sq_sqrt (by linarith : 0 ≤ 1 - qcos ^ 2)]; ring
    let w₀ : Euc 7 := eVec 0
    let w₁ : Euc 7 :=
      (Real.sqrt (1 - 2 * ρ) * qcos) • eVec 1 +
      Real.sqrt (2 * ρ) • eVec 2 +
      (Real.sqrt (1 - 2 * ρ) * qsin) • eVec 4
    have hw₁_sq : ‖w₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hsum7 : ∑ i : Fin 7, ‖w₁ i‖ ^ 2 =
          (Real.sqrt (1 - 2 * ρ) * qcos) ^ 2 + Real.sqrt (2 * ρ) ^ 2 +
            (Real.sqrt (1 - 2 * ρ) * qsin) ^ 2 := by
        have hw1 : w₁ 1 = Real.sqrt (1 - 2 * ρ) * qcos := by simp [w₁, eVec_apply]
        have hw2 : w₁ 2 = Real.sqrt (2 * ρ) := by simp [w₁, eVec_apply]
        have hw4 : w₁ 4 = Real.sqrt (1 - 2 * ρ) * qsin := by simp [w₁, eVec_apply]
        have hz : ∀ i : Fin 7, i ≠ 1 → i ≠ 2 → i ≠ 4 → w₁ i = 0 := fun i h1 h2 h4 => by
          simp [w₁, eVec_apply, h1, h2, h4]
        rw [Fin.sum_univ_seven, hw1, hw2, hw4,
          hz 0 (by omega) (by omega) (by omega), hz 3 (by omega) (by omega) (by omega),
          hz 5 (by omega) (by omega) (by omega), hz 6 (by omega) (by omega) (by omega)]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [hsum7]
      have h1 : Real.sqrt (1 - 2 * ρ) ^ 2 = 1 - 2 * ρ := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt (2 * ρ) ^ 2 = 2 * ρ := Real.sq_sqrt (by linarith)
      linear_combination (qcos ^ 2 + qsin ^ 2) * h1 + h2 + (1 - 2 * ρ) * hq_sq
    have hw₀₁ : @inner ℝ (Euc 7) _ w₀ w₁ = 0 := by
      simp [w₀, w₁, inner_add_right, inner_smul_right, inner_eVec]
    obtain ⟨μ, hμ_le, hμ3⟩ := exists_real_cube_root_unit
      (by rwa [abs_of_pos hM_pos] : |M| ≤ 1)
    have hμ2 : μ ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg μ) hμ_le
    set ν : ℝ := Real.sqrt (1 - μ ^ 2)
    have hμν : μ ^ 2 + ν ^ 2 = 1 := by
      simp only [ν, Real.sq_sqrt (by linarith : 0 ≤ 1 - μ ^ 2)]; ring
    let v₀ : Euc 7 := μ • w₀ + ν • eVec 5
    let v₁ : Euc 7 := μ • w₁ + ν • eVec 6
    have hv₀_n : ‖v₀‖ = 1 := by
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        have hor : @inner ℝ (Euc 7) _ w₀ (eVec 5) = 0 := by simp [w₀, inner_eVec]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hw₀n : ‖w₀‖ = 1 := by simp [w₀, eVec]
        have he5 : ‖(eVec 5 : Euc 7)‖ = 1 := by simp [eVec]
        rw [hw₀n, he5, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hor, mul_zero, mul_zero, mul_zero,
          add_zero, hμν]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v₀])
    have hv₁_n : ‖v₁‖ = 1 := by
      have hsq : ‖v₁‖ ^ 2 = 1 := by
        have hor : @inner ℝ (Euc 7) _ w₁ (eVec 6) = 0 := by
          simp [w₁, inner_add_left, inner_smul_left, inner_eVec]
        have hw₁n : ‖w₁‖ = 1 :=
          (sq_eq_one_iff.mp hw₁_sq).resolve_right (by linarith [norm_nonneg w₁])
        have he6 : ‖(eVec 6 : Euc 7)‖ = 1 := by simp [eVec]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hw₁n, he6, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hor, mul_zero, mul_zero, mul_zero,
          add_zero, hμν]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v₁])
    have hv₀₁ : @inner ℝ (Euc 7) _ v₀ v₁ = 0 := by
      simp [v₀, v₁, w₀, w₁, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_eVec]
    let _ := hw₀₁
    let sCoord : Euc 2 →ₗ[ℝ] ℝ :=
      { toFun := fun x => @inner ℝ (Euc 2) _ u₀ x
        map_add' := fun x y => inner_add_right _ _ _
        map_smul' := fun r x => by simp [inner_smul_right] }
    let tCoord : Euc 2 →ₗ[ℝ] ℝ :=
      { toFun := fun x => @inner ℝ (Euc 2) _ u₁ x
        map_add' := fun x y => inner_add_right _ _ _
        map_smul' := fun r x => by simp [inner_smul_right] }
    have hx_decomp : ∀ x : Euc 2, x = sCoord x • u₀ + tCoord x • u₁ := by
      intro x
      ext i
      fin_cases i <;>
        simp only [sCoord, tCoord, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
          Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, u₁, WithLp.equiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · change x 0 = (x 0 * u₀ 0 + x 1 * u₀ 1) * u₀ 0 + (x 0 * -u₀ 1 + x 1 * u₀ 0) * -u₀ 1
        linear_combination -x 0 * hu₀_sq
      · change x 1 = (x 0 * u₀ 0 + x 1 * u₀ 1) * u₀ 1 + (x 0 * -u₀ 1 + x 1 * u₀ 0) * u₀ 0
        linear_combination -x 1 * hu₀_sq
    let Ulin : Euc 2 →ₗ[ℝ] Euc 7 :=
      { toFun := fun x => sCoord x • v₀ + tCoord x • v₁
        map_add' := fun x y => by simp only [map_add, add_smul]; abel
        map_smul' := fun r x => by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
    let U : Euc 2 →ₗᵢ[ℝ] Euc 7 :=
      { toLinearMap := Ulin
        norm_map' := fun x => by
          have h1 : ‖Ulin x‖ ^ 2 = sCoord x ^ 2 + tCoord x ^ 2 := by
            simp only [Ulin, LinearMap.coe_mk, AddHom.coe_mk]
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs, hv₀_n, hv₁_n, mul_one, mul_one, sq_abs, sq_abs,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv₀₁,
              mul_zero, mul_zero, mul_zero, add_zero]
          have h2 : ‖x‖ ^ 2 = sCoord x ^ 2 + tCoord x ^ 2 := by
            conv_lhs => rw [hx_decomp x]
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs, hu₀, hu₁, mul_one, mul_one, sq_abs, sq_abs,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real, hu_orth,
              mul_zero, mul_zero, mul_zero, add_zero]
          exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) (h1.trans h2.symm) }
    refine ⟨U, fun x => ?_⟩
    set s : ℝ := sCoord x
    set t : ℝ := tCoord x
    have hlhs : evalEuc f x = M * (s ^ 3 + a * s * t ^ 2 + c * t ^ 3) := by
      conv_lhs => rw [hx_decomp x]
      have h := hg_eq s t
      simp only [g, hd₀, hb0, one_mul, zero_mul, add_zero] at h
      have := (div_eq_iff hM_pos.ne').mp h
      linarith
    have hrhs : evalEuc cartanCubic (U x) = M * (s ^ 3 + a * s * t ^ 2 + c * t ^ 3) := by
      have hc0 : (s • v₀ + t • v₁) 0 = s * μ := by
        simp [v₀, v₁, w₀, w₁, eVec_apply]
      have hc1 : (s • v₀ + t • v₁) 1 = t * (μ * (Real.sqrt (1 - 2 * ρ) * qcos)) := by
        simp [v₀, v₁, w₀, w₁, eVec_apply]
      have hc2 : (s • v₀ + t • v₁) 2 = t * (μ * Real.sqrt (2 * ρ)) := by
        simp [v₀, v₁, w₀, w₁, eVec_apply]
      have hc3 : (s • v₀ + t • v₁) 3 = 0 := by
        simp [v₀, v₁, w₀, w₁, eVec_apply]
      have hc4 : (s • v₀ + t • v₁) 4 = t * (μ * (Real.sqrt (1 - 2 * ρ) * qsin)) := by
        simp [v₀, v₁, w₀, w₁, eVec_apply]
      change MvPolynomial.eval (fun i => (s • v₀ + t • v₁) i) cartanCubic = _
      simp only [cartanCubic, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C, hc0, hc1, hc2, hc3, hc4]
      have hs12 : Real.sqrt (1 - 2 * ρ) ^ 2 = 1 - 2 * ρ := Real.sq_sqrt (by linarith)
      have hs2ρ : Real.sqrt (2 * ρ) ^ 2 = 2 * ρ := Real.sq_sqrt (by linarith)
      have ha_eq : a = 9 * ρ - 3 := by simp only [ρ]; ring
      rw [← hμ3, ha_eq, ← hqcos_mul]
      simp only [cmax]
      linear_combination
        ((3 / 2) * s * t ^ 2 * μ ^ 3 +
          (3 * Real.sqrt 3 / 2) * t ^ 3 * μ ^ 3 * Real.sqrt (1 - 2 * ρ) * qcos) * hs2ρ -
        3 * s * t ^ 2 * μ ^ 3 * (qcos ^ 2 + qsin ^ 2) * hs12 -
        3 * s * t ^ 2 * μ ^ 3 * (1 - 2 * ρ) * hq_sq
    rw [hlhs, hrhs]

private lemma exists_universal_cubic_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : Euc n →ₗᵢ[ℝ] Euc N,
          ∀ x : Euc n, evalEuc f x = evalEuc F (U x) := by
  obtain ⟨N, F, hF, huniv⟩ := exists_universal_cubic_two
  refine ⟨N, F, hF, fun f hf => ?_⟩
  let incl : Fin n → Fin 2 := Fin.castLE hn
  have hinj : Function.Injective incl := Fin.castLE_injective hn
  let fExt : MvPolynomial (Fin 2) ℝ := MvPolynomial.rename incl f
  have hfExt_eval : ∀ y : Euc 2,
      evalEuc fExt y = evalEuc f ((WithLp.equiv 2 (Fin n → ℝ)).symm fun i => y (incl i)) := by
    intro y
    simp only [fExt, evalEuc, MvPolynomial.eval_rename]
    rfl
  have hfExt : IsBoundedHomog 3 2 fExt := by
    refine ⟨hf.1.rename_isHomogeneous (f := incl), fun y hy => ?_⟩
    change |evalEuc fExt y| ≤ 1
    rw [hfExt_eval y]
    set x : Euc n := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => y (incl i)
    have hx_le : ‖x‖ ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc
          ∑ i : Fin n, ‖x i‖ ^ 2 = ∑ i ∈ Finset.univ.map ⟨incl, hinj⟩, ‖y i‖ ^ 2 := by
            rw [Finset.sum_map]; rfl
          _ ≤ ∑ i : Fin 2, ‖y i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => sq_nonneg _
      rw [hy, one_pow] at hsq
      exact le_of_sq_le_sq (by linarith) zero_le_one
    by_cases hx0 : ‖x‖ = 0
    · have hxz : x = 0 := norm_eq_zero.mp hx0
      have h0 : evalEuc f 0 = 0 := by simpa using evalEuc_smul hf.1 0 (0 : Euc n)
      rw [hxz, h0, abs_zero]; exact zero_le_one
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      set u : Euc n := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
      have heq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      rw [heq, evalEuc_smul hf.1, abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le 3)]
      calc
        ‖x‖ ^ 3 * |evalEuc f u| ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hx_pos.le hx_le) (hf.2 u hu) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  obtain ⟨U, hU⟩ := huniv fExt hfExt
  let embLin : Euc n →ₗ[ℝ] Euc 2 :=
    { toFun := fun x => ∑ i : Fin n, x i • eVec (incl i)
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  have hemb_incl : ∀ (x : Euc n) (i : Fin n), embLin x (incl i) = x i := by
    intro x i; simp [embLin, eVec_apply, hinj.eq_iff]
  let emb : Euc n →ₗᵢ[ℝ] Euc 2 :=
    { toLinearMap := embLin
      norm_map' := fun x => by
        have hsq : ‖embLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hout : ∀ j : Fin 2, j ∉ Finset.univ.map ⟨incl, hinj⟩ → embLin x j = 0 := by
            intro j hj
            simp only [Finset.mem_map, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, not_exists] at hj
            simp only [embLin, LinearMap.coe_mk, AddHom.coe_mk, euc_sum_apply,
              PiLp.smul_apply, smul_eq_mul, eVec_apply]
            exact Finset.sum_eq_zero fun i _ => by rw [if_neg (Ne.symm (hj i)), mul_zero]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨incl, hinj⟩))
            (fun j _ hj => by simp [hout j hj]), Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ => by simp [hemb_incl]
        exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq }
  refine ⟨U.comp emb, fun x => ?_⟩
  have h := hU (emb x)
  rw [hfExt_eval] at h
  have hback : ((WithLp.equiv 2 (Fin n → ℝ)).symm fun i => emb x (incl i)) = x := by
    ext i; exact hemb_incl x i
  rw [hback] at h
  exact h

/-! ### Section 9. Exported main theorems -/

/-- Negative resolution of MathOverflow question #370517: there is not, for every `n : ℕ`,
a universal homogeneous cubic polynomial `F ∈ B_{3, N}` whose linear-isometric restrictions
exhaust `B_{3, n}`. -/
theorem mathoverflow_370517 :
    ¬ (∀ n : ℕ, ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i => x i) f =
              MvPolynomial.eval (fun i => (U x) i) F) :=
  not_main

/-- Quantitative non-existence: for every `n ≥ 6`, no `N : ℕ` and `F ∈ B_{3, N}` represent
every `f ∈ B_{3, n}` via a linear isometry `U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ`. -/
theorem not_exists_universal_cubic (n : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
          ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
            ∀ x : EuclideanSpace ℝ (Fin n),
              MvPolynomial.eval (fun i => x i) f =
                MvPolynomial.eval (fun i => (U x) i) F :=
  not_exists_universal_cubic_ge_six hn

/-- Affirmative low-dimensional counterpart: for every `n ≤ 2`, there exists a universal
homogeneous cubic polynomial `F ∈ B_{3, 7}` (in fact `F(X, z₅, z₆) = √6 tr(X³)` on
`Sym₃⁰(ℝ) ⊕ ℝ²`) whose linear-isometric restrictions exhaust `B_{3, n}`. -/
theorem exists_universal_cubic_le_two (n : ℕ) (hn : n ≤ 2) :
    ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i => x i) f =
              MvPolynomial.eval (fun i => (U x) i) F :=
  exists_universal_cubic_of_le_two hn

set_option linter.hashCommand false in
/--
info: 'Mathoverflow370517.mathoverflow_370517' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mathoverflow_370517

set_option linter.hashCommand false in
/--
info: 'Mathoverflow370517.not_exists_universal_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_exists_universal_cubic

set_option linter.hashCommand false in
/--
info: 'Mathoverflow370517.exists_universal_cubic_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_universal_cubic_le_two

end Mathoverflow370517

end
