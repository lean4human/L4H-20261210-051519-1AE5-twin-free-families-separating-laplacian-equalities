-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.SpectralGraph.TwinFreeThetaSeparation

open D5.S3.Combinatorics.SpectralGraph

private theorem eigenspace_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    AKS2610.eigenspace M μ = Module.End.eigenspace (Matrix.toLin' M) μ := by
  apply Submodule.ext
  intro v
  change (Matrix.toLin' M v - μ • v = 0) ↔ v ∈ Module.End.eigenspace (Matrix.toLin' M) μ
  exact sub_eq_zero.trans Module.End.mem_eigenspace_iff.symm

private theorem maximumMultiplicity_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    AKS2610.maximumMultiplicity M = TwinFreeThetaStructure.maximumMultiplicity M := by
  have eigenvalue_iff (μ : ℝ) :
      AKS2610.eigenspace M μ ≠ ⊥ ↔ Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
    rw [Module.End.hasEigenvalue_iff, eigenspace_eq]
  have multiplicity_eq (μ : ℝ) :
      Module.finrank ℝ (AKS2610.eigenspace M μ) = TwinFreeThetaStructure.multiplicity M μ :=
    congrArg (fun E : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ E) (eigenspace_eq M μ)
  unfold AKS2610.maximumMultiplicity TwinFreeThetaStructure.maximumMultiplicity
  refine congrArg (fun values : Set ℕ => sSup values) (Set.ext ?_)
  intro m
  constructor
  · rintro ⟨μ, hnonzero, hm⟩
    exact ⟨μ, (eigenvalue_iff μ).mp hnonzero, hm.trans (multiplicity_eq μ)⟩
  · rintro ⟨μ, heigenvalue, hm⟩
    exact ⟨μ, (eigenvalue_iff μ).mpr heigenvalue, hm.trans (multiplicity_eq μ).symm⟩

private theorem mmL_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    AKS2610.mmL G = TwinFreeThetaStructure.mmL G := by
  classical
  have hL : TwinFreeThetaStructure.mmL G =
      TwinFreeThetaStructure.maximumMultiplicity (G.lapMatrix ℝ) := Nat.add_zero _
  exact (maximumMultiplicity_eq (G.lapMatrix ℝ)).trans hL.symm

private theorem mmQ_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    AKS2610.mmQ G = TwinFreeThetaStructure.mmQ G := by
  have hQ : AKS2610.signlessLaplacian G = TwinFreeThetaStructure.signlessLaplacian G := rfl
  calc
    AKS2610.mmQ G = AKS2610.maximumMultiplicity (TwinFreeThetaStructure.signlessLaplacian G) :=
      congrArg AKS2610.maximumMultiplicity hQ
    _ = TwinFreeThetaStructure.mmQ G := maximumMultiplicity_eq _

private theorem resolves_iff_distinguishes {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    AKS2610.Resolves G S ↔ ∀ u v : Fin n, u ≠ v → ∃ s ∈ S, G.dist u s ≠ G.dist v s := by
  classical
  unfold AKS2610.Resolves Function.Injective
  constructor
  · intro h u v huv
    by_contra hdist
    apply huv
    apply h
    funext s
    by_contra hne
    exact hdist ⟨s.val, s.property, hne⟩
  · intro h u v hdist
    by_contra huv
    obtain ⟨s, hs, hne⟩ := h u v huv
    exact hne (congrFun hdist ⟨s, hs⟩)

private theorem metricDimension_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    AKS2610.metricDimension G = TwinFreeThetaStructure.metricDimension G := by
  unfold AKS2610.metricDimension TwinFreeThetaStructure.metricDimension
  refine congrArg (fun sizes : Set ℕ => sInf sizes) (Set.ext ?_)
  intro m
  change (∃ S : Finset (Fin n), AKS2610.Resolves G S ∧ m = S.card) ↔
    (∃ S : Finset (Fin n), TwinFreeThetaStructure.ResolvingSet G S ∧ S.card = m)
  constructor
  · rintro ⟨S, hS, hm⟩
    refine ⟨S, ?_, hm.symm⟩
    intro u v huv
    exact hS huv
  · rintro ⟨S, hS, hm⟩
    refine ⟨S, ?_, hm.symm⟩
    intro u v huv
    exact hS u v huv

theorem wishpool_solution : wishpool_target_prop := by
  have upstream := TwinFreeThetaSeparation.result
  unfold TwinFreeThetaSeparation.claim at upstream
  obtain ⟨orders, graphs, hgraphs, hnoniso⟩ := upstream
  unfold wishpool_target_prop
  refine ⟨orders, graphs, ?_, hnoniso⟩
  intro i
  obtain ⟨hconnected, htwin, hseparates⟩ := hgraphs i
  have htwin_target : AKS2610.TwinFree (graphs i) := by
    intro u v huv hsame
    exact htwin u v ⟨huv, hsame⟩
  refine ⟨hconnected, htwin_target, ?_⟩
  simpa only [mmL_eq, mmQ_eq, metricDimension_eq] using hseparates
