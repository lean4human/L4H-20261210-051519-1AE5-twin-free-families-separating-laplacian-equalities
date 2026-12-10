import Mathlib

/-- Distinct vertices have different neighborhoods after deleting each other. -/
def AKS2610.TwinFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, u ≠ v → G.neighborSet u \ {v} ≠ G.neighborSet v \ {u}

/-- Distances to the chosen vertices give an injective representation. -/
def AKS2610.Resolves {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  Function.Injective (fun u : Fin n => fun s : S => G.dist u s.val)

/-- The minimum cardinality of a resolving set in a connected graph. -/
noncomputable def AKS2610.metricDimension {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (Fin n), AKS2610.Resolves G S ∧ m = S.card}

/-- The real eigenspace at a scalar is the kernel of the shifted operator. -/
noncomputable def AKS2610.eigenspace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (eigenvalue : ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (Matrix.toLin' M - eigenvalue • LinearMap.id)

/-- Maximize geometric multiplicity over all real eigenvalues. -/
noncomputable def AKS2610.maximumMultiplicity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sSup {m : ℕ | ∃ eigenvalue : ℝ, AKS2610.eigenspace M eigenvalue ≠ ⊥ ∧
    m = Module.finrank ℝ (AKS2610.eigenspace M eigenvalue)}

noncomputable def AKS2610.signlessLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact G.degMatrix ℝ + G.adjMatrix ℝ

noncomputable def AKS2610.mmL {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact AKS2610.maximumMultiplicity (G.lapMatrix ℝ)

noncomputable def AKS2610.mmQ {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  AKS2610.maximumMultiplicity (AKS2610.signlessLaplacian G)

/-- Problem 30 from arXiv:2610.26875v1. -/
def wishpool_target_prop : Prop :=
  ∃ orders : ℕ → ℕ,
    ∃ graphs : (i : ℕ) → SimpleGraph (Fin (orders i)),
      (∀ i : ℕ, (graphs i).Connected ∧ AKS2610.TwinFree (graphs i) ∧
        ((AKS2610.mmL (graphs i) = AKS2610.metricDimension (graphs i) ∧
            AKS2610.mmQ (graphs i) ≠ AKS2610.metricDimension (graphs i)) ∨
          (AKS2610.mmQ (graphs i) = AKS2610.metricDimension (graphs i) ∧
            AKS2610.mmL (graphs i) ≠ AKS2610.metricDimension (graphs i)))) ∧
      (∀ i j : ℕ, i ≠ j → ¬ Nonempty ((graphs i).Iso (graphs j)))
