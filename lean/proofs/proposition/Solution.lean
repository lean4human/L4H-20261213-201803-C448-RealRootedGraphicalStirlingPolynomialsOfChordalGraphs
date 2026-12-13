import Target

open scoped BigOperators
open Polynomial

def ChordalWitness.edge (i j : Fin 5) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && b == 2) ||
  (a == 2 && (b == 3 || b == 4)) ||
  (a == 3 && b == 4)

def ChordalWitness.graph : SimpleGraph (Fin 5) where
  Adj i j := ChordalWitness.edge i j = true
  symm := ⟨by
    intro i j h
    simpa [ChordalWitness.edge, min_comm, max_comm] using h⟩
  loopless := ⟨by
    intro i
    fin_cases i <;> decide⟩

def ChordalWitness.succ {k : ℕ} (i : Fin (k+4)) : Fin (k+4) :=
  ⟨(i.val+1)%(k+4), Nat.mod_lt _ (by omega)⟩

def ChordalWitness.hasChord (k : ℕ) (f : Fin (k+4) → Fin 5) : Prop :=
  Function.Injective f →
  (∀ i, ChordalWitness.edge (f i) (f (ChordalWitness.succ i)) = true) →
  ∃ i j, i ≠ j ∧ ChordalWitness.succ i ≠ j ∧ ChordalWitness.succ j ≠ i ∧
    ChordalWitness.edge (f i) (f j) = true

theorem ChordalWitness.chord0 (f : Fin 4 → Fin 5) : ChordalWitness.hasChord 0 f := by
  revert f
  unfold ChordalWitness.hasChord Function.Injective
  decide +kernel

theorem ChordalWitness.chord1 (f : Fin 5 → Fin 5) : ChordalWitness.hasChord 1 f := by
  revert f
  unfold ChordalWitness.hasChord Function.Injective
  decide +kernel

theorem ChordalWitness.chordal : graphicalStirlingChordal ChordalWitness.graph := by
  intro k f
  have h : k + 4 ≤ 5 := by
    simpa using Fintype.card_le_of_embedding f
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · exact ChordalWitness.chord0 f f.injective
  · exact ChordalWitness.chord1 f f.injective

def ChordalWitness.supported (p : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i, p i = i ∨ ChordalWitness.edge i (p i) = true

instance ChordalWitness.supportedDecidable (p : Equiv.Perm (Fin 5)) :
    Decidable (ChordalWitness.supported p) :=
  inferInstanceAs (Decidable (∀ i, p i = i ∨ ChordalWitness.edge i (p i) = true))

def ChordalWitness.count (k : ℕ) : ℕ :=
  (Finset.univ.filter fun (p : Equiv.Perm (Fin 5)) =>
    ChordalWitness.supported p ∧ p.partition.parts.card = k).card

theorem ChordalWitness.count_eq (k : ℕ) :
    graphicalStirlingOrdinaryCount ChordalWitness.graph k = ChordalWitness.count k := by
  unfold graphicalStirlingOrdinaryCount graphicalStirlingPermutations ChordalWitness.count
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i => ?_, h.2⟩
    by_cases hi : p i = i
    · exact Or.inl hi
    · exact Or.inr (h.1 i hi)
  · intro h
    exact ⟨fun i hi => (h.1 i).resolve_left hi, h.2⟩

theorem ChordalWitness.counts :
    ChordalWitness.count 1 = 2 ∧ ChordalWitness.count 2 = 8 ∧
      ChordalWitness.count 3 = 13 ∧ ChordalWitness.count 4 = 7 ∧ ChordalWitness.count 5 = 1 := by
  decide +kernel

theorem ChordalWitness.polynomial :
    graphicalCyclePolynomial ChordalWitness.graph =
      X * (X^4 + 7*X^3 + 13*X^2 + 8*X + 2) := by
  rw [graphicalCyclePolynomial]
  simp_rw [ChordalWitness.count_eq]
  obtain ⟨h1,h2,h3,h4,h5⟩ := ChordalWitness.counts
  have hI : Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Finset.sum_insert, h1,h2,h3,h4,h5, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

noncomputable def ChordalWitness.quartic : Polynomial ℂ :=
  X^4 + 7*X^3 + 13*X^2 + 8*X + 2

noncomputable def ChordalWitness.reversed : Polynomial ℂ :=
  X^4 + C 4 * X^3 + C (13/2) * X^2 + C (7/2) * X + C (1/2)

theorem ChordalWitness.reversed_degree : ChordalWitness.reversed.natDegree = 4 := by
  unfold ChordalWitness.reversed
  compute_degree!

theorem ChordalWitness.reversed_monic : ChordalWitness.reversed.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, ChordalWitness.reversed_degree]
  norm_num [ChordalWitness.reversed, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

theorem ChordalWitness.eval_inverse (z : ℂ) (hz : z ≠ 0) :
    ChordalWitness.quartic.eval z⁻¹ * z^4 = 2 * ChordalWitness.reversed.eval z := by
  simp [ChordalWitness.quartic, ChordalWitness.reversed]
  field_simp
  ring

theorem ChordalWitness.coefficients (a b c e : ℂ)
    (h : ChordalWitness.reversed = (X - C a)*(X - C b)*(X - C c)*(X - C e)) :
    a+b+c+e = -4 ∧ a*b+a*c+a*e+b*c+b*e+c*e = 13/2 := by
  have hExpand : (X - C a)*(X - C b)*(X - C c)*(X - C e) =
      X^4 - C (a+b+c+e)*X^3 + C (a*b+a*c+a*e+b*c+b*e+c*e)*X^2 -
          C (a*b*c+a*b*e+a*c*e+b*c*e)*X + C (a*b*c*e) := by
    simp only [map_add, map_mul]
    ring
  rw [hExpand] at h
  have h3 := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
  have h2 := congrArg (fun p : Polynomial ℂ => p.coeff 2) h
  simp only [ChordalWitness.reversed, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at h3 h2
  norm_num at h3 h2
  refine ⟨?_, h2.symm⟩
  linear_combination -h3.symm

theorem ChordalWitness.reversed_nonreal :
    ∃ z : ℂ, ChordalWitness.reversed.eval z = 0 ∧ z.im ≠ 0 := by
  by_contra! H
  let p := ChordalWitness.reversed
  have hSplits : p.Splits := IsAlgClosed.splits p
  have hlen : p.roots.toList.length = 4 := by
    simpa using hSplits.natDegree_eq_card_roots.symm.trans ChordalWitness.reversed_degree
  obtain ⟨a,b,c,e,hlist⟩ := List.length_eq_four.mp hlen
  have hroot (z : ℂ) (hz : z ∈ p.roots.toList) : z.im = 0 := by
    apply H
    have hmem : z ∈ p.roots := Multiset.mem_toList.mp hz
    have hp : p ≠ 0 := ChordalWitness.reversed_monic.ne_zero
    exact (Polynomial.mem_roots hp).mp hmem
  have ha := hroot a (by simp [hlist])
  have hb := hroot b (by simp [hlist])
  have hc := hroot c (by simp [hlist])
  have he := hroot e (by simp [hlist])
  have hfac := hSplits.eq_prod_roots_of_monic ChordalWitness.reversed_monic
  rw [← Multiset.coe_toList p.roots, hlist] at hfac
  have hfac' : ChordalWitness.reversed = (X - C a)*(X - C b)*(X - C c)*(X - C e) := by
    simpa [mul_assoc] using hfac
  obtain ⟨h1,h2⟩ := ChordalWitness.coefficients a b c e hfac'
  have hsum : a.re+b.re+c.re+e.re = -4 := by
    simpa using congrArg Complex.re h1
  have hpair : a.re*b.re+a.re*c.re+a.re*e.re+b.re*c.re+b.re*e.re+c.re*e.re = 13/2 := by
    simpa [Complex.mul_re, Complex.div_re,ha,hb,hc,he] using congrArg Complex.re h2
  have hsum_sq : (a.re+b.re+c.re+e.re)^2 = 16 := by rw [hsum]; norm_num
  nlinarith [sq_nonneg (a.re-b.re), sq_nonneg (a.re-c.re), sq_nonneg (a.re-e.re),
    sq_nonneg (b.re-c.re), sq_nonneg (b.re-e.re), sq_nonneg (c.re-e.re)]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro allReal
  obtain ⟨z, hz, hi⟩ := ChordalWitness.reversed_nonreal
  have hne : z ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hz' : ChordalWitness.quartic.eval z⁻¹ = 0 := by
    have h := ChordalWitness.eval_inverse z hne
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 4 hne)
  have horig : (graphicalCyclePolynomial ChordalWitness.graph).eval z⁻¹ = 0 := by
    rw [ChordalWitness.polynomial]
    change (X * ChordalWitness.quartic).eval z⁻¹ = 0
    simp [hz']
  have hi' := allReal 5 ChordalWitness.graph (by decide) ChordalWitness.chordal z⁻¹ horig
  rw [Complex.inv_im] at hi'
  exact hi (neg_eq_zero.mp ((div_eq_zero_iff.mp hi').resolve_right
    (fun h => hne (Complex.normSq_eq_zero.mp h))))
