module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace Mathoverflow370517

/-- The set `B_{d, n}` of real homogeneous polynomials of degree `d` in `n` variables
bounded in absolute value by `1` on the Euclidean unit sphere. -/
def IsBoundedHomog (d n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |MvPolynomial.eval (fun i => x i) f| ≤ 1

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
              MvPolynomial.eval (fun i => (U x) i) F) := by
  sorry

/-- Quantitative non-existence: for every `n ≥ 6`, no `N : ℕ` and `F ∈ B_{3, N}` represent
every `f ∈ B_{3, n}` via a linear isometry `U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ`. -/
theorem not_exists_universal_cubic (n : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
          ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
            ∀ x : EuclideanSpace ℝ (Fin n),
              MvPolynomial.eval (fun i => x i) f =
                MvPolynomial.eval (fun i => (U x) i) F := by
  sorry

/-- Affirmative low-dimensional counterpart: for every `n ≤ 2`, there exists a universal
homogeneous cubic polynomial `F ∈ B_{3, N}` whose linear-isometric restrictions exhaust
`B_{3, n}`. -/
theorem exists_universal_cubic_le_two (n : ℕ) (hn : n ≤ 2) :
    ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i => x i) f =
              MvPolynomial.eval (fun i => (U x) i) F := by
  sorry

end Mathoverflow370517

end
