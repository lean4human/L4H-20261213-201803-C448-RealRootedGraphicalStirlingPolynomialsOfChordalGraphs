import Mathlib

open scoped Classical

def graphicalStirlingSupported {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ v, p v ≠ v → G.Adj v (p v)

noncomputable def graphicalStirlingPermutations {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => graphicalStirlingSupported G p ∧ p.partition.parts.card = k

noncomputable def graphicalStirlingOrdinaryCount {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) : ℕ :=
  (graphicalStirlingPermutations G k).card

noncomputable def graphicalCyclePolynomial {n : ℕ} (G : SimpleGraph (Fin n)) :
    Polynomial ℂ :=
  (Finset.Icc 1 n).sum fun k =>
    Polynomial.monomial k (graphicalStirlingOrdinaryCount G k : ℂ)

def graphicalStirlingChordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (m : ℕ) (cycleVertices : Fin (m + 4) ↪ Fin n),
    let successor (i : Fin (m + 4)) : Fin (m + 4) :=
      ⟨(i.val + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩
    (∀ i, G.Adj (cycleVertices i) (cycleVertices (successor i))) →
      ∃ i j, i ≠ j ∧ successor i ≠ j ∧ successor j ≠ i ∧
        G.Adj (cycleVertices i) (cycleVertices j)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → graphicalStirlingChordal G →
    ∀ z : ℂ, (graphicalCyclePolynomial G).eval z = 0 → z.im = 0
