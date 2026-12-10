import Mathlib

noncomputable def zetaEightEquations (k n : ℕ) :
    Set (FreeGroup (Fin (n - 1) ⊕ (Fin (n - 1) × Fin k)) × FreeGroup (Fin (n - 1) ⊕ (Fin (n - 1) × Fin k))) :=
  { p |
    (∃ i : Fin (n - 1), p = (FreeGroup.of (Sum.inl i) ^ 2, 1)) ∨
    (∃ i j : Fin (n - 1), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) ∧ p = (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inl j), FreeGroup.of (Sum.inl j) * FreeGroup.of (Sum.inl i))) ∨
    (∃ (i : Fin (n - 1)) (alpha : Fin k), p = (FreeGroup.of (Sum.inr (i, alpha)) ^ 2, 1)) ∨
    (∃ (i j : Fin (n - 1)) (alpha beta : Fin k), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) ∧
      p = (FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, beta)), FreeGroup.of (Sum.inr (j, beta)) * FreeGroup.of (Sum.inr (i, alpha)))) ∨
    (∃ (i j : Fin (n - 1)) (alpha : Fin k), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) ∧
      p = (FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inl j), FreeGroup.of (Sum.inl j) * FreeGroup.of (Sum.inr (i, alpha)))) ∨
    (∃ (i j : Fin (n - 1)) (alpha : Fin k), i.val + 1 = j.val ∧
      p = (FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, alpha)) * FreeGroup.of (Sum.inr (i, alpha)),
        FreeGroup.of (Sum.inr (j, alpha)) * FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, alpha)))) ∨
    (∃ (i j : Fin (n - 1)) (alpha beta : Fin k),
      i.val + 1 = j.val ∧ alpha.val < beta.val ∧
      p = (FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, beta)) * FreeGroup.of (Sum.inr (i, beta)),
        FreeGroup.of (Sum.inr (j, beta)) * FreeGroup.of (Sum.inr (i, beta)) * FreeGroup.of (Sum.inr (j, alpha)))) ∨
    (∃ (i j : Fin (n - 1)) (alpha beta : Fin k),
      i.val + 1 = j.val ∧ alpha.val < beta.val ∧
      p = (FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, alpha)) * FreeGroup.of (Sum.inr (i, beta)),
        FreeGroup.of (Sum.inr (j, beta)) * FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, alpha)))) ∨
    (∃ (i j : Fin (n - 1)) (alpha : Fin k), i.val + 1 = j.val ∧
      p = (FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, alpha)) * FreeGroup.of (Sum.inl i),
        FreeGroup.of (Sum.inl j) * FreeGroup.of (Sum.inr (i, alpha)) * FreeGroup.of (Sum.inr (j, alpha)))) }

/-- Each equation L=R contributes the group relator L*R^{-1}. -/
noncomputable def zetaEightRelators (k n : ℕ) : Set (FreeGroup (Fin (n - 1) ⊕ (Fin (n - 1) × Fin k))) :=
  { w | ∃ p ∈ zetaEightEquations k n, w = p.1 * p.2⁻¹ }

/-- The source group M_kVT_n as a quotient by precisely (11)-(19). -/
abbrev ZetaEightMultiVirtualTwin (k n : ℕ) := PresentedGroup (zetaEightRelators k n)

/-- The zeta_8 block on s_i, from Theorem 4.1(8). -/
noncomputable def zetaEightRealBlock (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-a, -(a ^ 2 - 1) / b; b, a]

/-- The zeta_8 block on rho_i^alpha, from Theorem 4.1(8). -/
noncomputable def zetaEightVirtualBlock (y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / y; y, 0]

/-- I_i, the given 2 by 2 block, and I_(n-i-2), using zero-based i. -/
noncomputable def zetaEightLocalBlock {n : ℕ} (i : Fin (n - 1)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun row col =>
    if row.val = i.val ∧ col.val = i.val then B 0 0
    else if row.val = i.val ∧ col.val = i.val + 1 then B 0 1
    else if row.val = i.val + 1 ∧ col.val = i.val then B 1 0
    else if row.val = i.val + 1 ∧ col.val = i.val + 1 then B 1 1
    else if row = col then 1 else 0

/-- Literal generator matrices, including the identity outside the local block. -/
noncomputable def zetaEightGeneratorMatrix {k n : ℕ} (a b : ℂ) (y : Fin k → ℂ) :
    (Fin (n - 1) ⊕ (Fin (n - 1) × Fin k)) → Matrix (Fin n) (Fin n) ℂ
  | Sum.inl i => zetaEightLocalBlock i (zetaEightRealBlock a b)
  | Sum.inr (i, alpha) => zetaEightLocalBlock i (zetaEightVirtualBlock (y alpha))

/-- A representation is zeta_8 exactly when it has the prescribed generator images. -/
def IsZetaEightRepresentation {k n : ℕ} (a b : ℂ) (y : Fin k → ℂ)
    (f : ZetaEightMultiVirtualTwin k n →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∀ g : Fin (n - 1) ⊕ (Fin (n - 1) × Fin k),
    (f (PresentedGroup.of g) : Matrix (Fin n) (Fin n) ℂ) = zetaEightGeneratorMatrix a b y g

/-- Question 4.3, affirmative universal reading. Existence prevents a vacuous
faithfulness assertion about the representation prescribed by the source. -/
def wishpool_target_prop : Prop :=
  ∀ (k n : ℕ), 1 ≤ k → 3 ≤ n →
    ∀ (a b : ℂ) (y : Fin k → ℂ),
      a ≠ 0 → a ≠ 1 → a ≠ -1 → b ≠ 0 → (∀ alpha : Fin k, y alpha ≠ 0) →
        (∃ f : ZetaEightMultiVirtualTwin k n →* Matrix.GeneralLinearGroup (Fin n) ℂ,
          IsZetaEightRepresentation a b y f) ∧
        ∀ f : ZetaEightMultiVirtualTwin k n →* Matrix.GeneralLinearGroup (Fin n) ℂ,
          IsZetaEightRepresentation a b y f → Function.Injective f
