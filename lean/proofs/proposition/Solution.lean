-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation

open D5.S3.Quantum.SpinChains

private theorem orderedProduct_eq {α : Type} [Monoid α] (f : ℕ → α) (k : ℕ) :
    BytskoConjecture3.orderedProduct f k =
      QuantumGroupChainRealSpectrumRefutation.orderedProduct f k := by
  induction k with
  | zero =>
    simp only [BytskoConjecture3.orderedProduct, QuantumGroupChainRealSpectrumRefutation.orderedProduct]
  | succ k ih =>
    simp only [BytskoConjecture3.orderedProduct, QuantumGroupChainRealSpectrumRefutation.orderedProduct, ih]

private theorem projector_eq (n s : ℕ) (γ : ℝ) :
    BytskoConjecture3.projector n s γ =
      QuantumGroupChainRealSpectrumRefutation.projector n s γ := by
  have qnum_eq : BytskoConjecture3.qnum = QuantumGroupChainRealSpectrumRefutation.qnum := rfl
  have casimirValue_eq : BytskoConjecture3.casimirValue γ =
      QuantumGroupChainRealSpectrumRefutation.casimirValue γ := rfl
  have tensorCasimir_eq : BytskoConjecture3.tensorCasimir n γ =
      QuantumGroupChainRealSpectrumRefutation.tensorCasimir n γ := rfl
  simp only [BytskoConjecture3.projector, QuantumGroupChainRealSpectrumRefutation.projector,
    orderedProduct_eq, qnum_eq, casimirValue_eq, tensorCasimir_eq]

private theorem siteOperator_eq {R : Type} [Zero R] {n N : ℕ} (m : Fin (N - 1))
    (P : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) R) :
    BytskoConjecture3.siteOperator (n := n) (N := N) m P =
      QuantumGroupChainRealSpectrumRefutation.siteOperator (n := n) (N := N) m P := rfl

private theorem hamiltonian_eq (n s N : ℕ) (γ : ℝ) (a : Fin (N - 1) → ℝ) :
    BytskoConjecture3.hamiltonian n s N γ a =
      QuantumGroupChainRealSpectrumRefutation.hamiltonian n s N γ a := by
  simp only [BytskoConjecture3.hamiltonian, QuantumGroupChainRealSpectrumRefutation.hamiltonian,
    projector_eq, siteOperator_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, QuantumGroupChainRealSpectrumRefutation.claim, hamiltonian_eq,
    BytskoConjecture3.qnum, QuantumGroupChainRealSpectrumRefutation.qnum] using
    QuantumGroupChainRealSpectrumRefutation.result
