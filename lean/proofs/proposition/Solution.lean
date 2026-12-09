-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation

open D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation

private theorem walk_eq {k : ℕ} (p : CoulterDoMatching k) (x : Fin (2 * k)) (n : ℕ) :
    coulterDoWalk p x n = walk p x n := by
  have partner_eq : coulterDoIdentityPartner k = ep k := rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [coulterDoWalk, walk, ih, partner_eq]

private theorem weight_eq {K : Type*} [One K] {k : ℕ}
    (b : K) (p : CoulterDoMatching k) (a c : Fin (2 * k)) :
    coulterDoWeight b p a c = weight b p a c := by
  have hcharge (x : Fin (2 * k)) : coulterDoCharge p x = charge p x := by
    unfold coulterDoCharge charge
    simp_rw [walk_eq]
  by_cases h : charge p a = charge p c <;> simp [coulterDoWeight, weight, hcharge, h]

private theorem operator_eq {K : Type*} [CommRing K] (b : K) (k i : ℕ) :
    coulterDoJ b k i = J b k i := by
  apply LinearMap.ext
  intro v
  funext p
  have swap_eq (a c : Fin (2 * k)) : coulterDoSwap a c p = act a c p := rfl
  simp only [coulterDoJ, J, LinearMap.coe_mk, AddHom.coe_mk, weight_eq, swap_eq]

private theorem orbit_eq {K : Type*} [CommRing K] (b : K) (k : ℕ) :
    coulterDoOrbit b k = X b k := by
  have generators_eq : coulterDoJ b k = J b k := funext (operator_eq b k)
  have identity_eq : coulterDoIdentityMatching k = e k := rfl
  have vector_eq : coulterDoIdentityVector (K := K) k = single (K := K) k := by
    funext p
    by_cases h : p = e k <;> simp [coulterDoIdentityVector, single, identity_eq, h]
  simp only [coulterDoOrbit, X, generators_eq, vector_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, orbit_eq, operator_eq] using result
