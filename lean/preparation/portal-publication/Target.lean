import Mathlib

open scoped BigOperators Polynomial

/-- Pair partitions as partner involutions on labels shifted down by one. -/
abbrev CoulterDoMatching (k : ℕ) := {p : Fin (2 * k) → Fin (2 * k) //
  Function.Involutive p ∧ ∀ x, p x ≠ x}
/-- The partners of the consecutive identity pairs. -/
def coulterDoIdentityPartner (k : ℕ) (x : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    have := x.isLt
    split <;> omega⟩

def coulterDoIdentityMatching (k : ℕ) : CoulterDoMatching k := ⟨coulterDoIdentityPartner k, by
  constructor
  · intro x
    apply Fin.ext
    simp only [coulterDoIdentityPartner]
    split <;> split <;> omega
  · intro x h
    have hh := congrArg Fin.val h
    simp only [coulterDoIdentityPartner] at hh
    split at hh <;> omega⟩

private instance instDecidableEqCoulterDoMatching (k : ℕ) : DecidableEq (CoulterDoMatching k) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- Relabelling by the transposition of two endpoints. -/
def coulterDoSwap {k} (a c : Fin (2 * k)) (p : CoulterDoMatching k) : CoulterDoMatching k :=
  ⟨fun x => Equiv.swap a c (p.val (Equiv.swap a c x)), by
    constructor
    · intro x
      simp only [Equiv.swap_apply_self]
      rw [p.property.1, Equiv.swap_apply_self]
    · intro x h
      have hh := congrArg (Equiv.swap a c) h
      simp only [Equiv.swap_apply_self] at hh
      exact p.property.2 _ hh⟩

/-- Follow alternating identity and matching edges, starting with an identity edge. -/
def coulterDoWalk {k} (p : CoulterDoMatching k) (x : Fin (2 * k)) : ℕ → Fin (2 * k)
  | 0 => x
  | n + 1 => if n % 2 = 0 then coulterDoIdentityPartner k (coulterDoWalk p x n) else p.val (coulterDoWalk p x n)

/-- The parity of the position of the component maximum in the walk gives the
charge of the starting vertex. Here true denotes positive. -/
def coulterDoCharge {k} (p : CoulterDoMatching k) (x : Fin (2 * k)) : Bool :=
  let best := (List.range (2 * k)).foldl (fun best n =>
    let u := (coulterDoWalk p x n).val
    if best.1 < u then (u, n % 2 == 0) else best) (x.val, true)
  best.2

/-- Definition 4.1 applied to the output matching and its transposed input. -/
def coulterDoWeight {K : Type*} [One K] (b : K) {k} (p : CoulterDoMatching k) (a c : Fin (2 * k)) : K :=
  if coulterDoCharge p a = coulterDoCharge p c then 1 else b

/-- Definition 5.1 in coefficient form. Each transposition is an involution, so
its contribution at an output matching comes from the transposed input.
Indices outside 1 through k yield the zero operator. -/
def coulterDoJ {K : Type*} [CommRing K] (b : K) (k i : ℕ) :
    (CoulterDoMatching k → K) →ₗ[K] (CoulterDoMatching k → K) where
  toFun w p := if hi : 0 < i ∧ i ≤ k then
    ∑ a : Fin (2*i-2),
      let aa : Fin (2 * k) := ⟨a.val, by omega⟩
      let c : Fin (2 * k) := ⟨2*i-2, by omega⟩
      coulterDoWeight b p aa c * w (coulterDoSwap aa c p)
    else 0
  map_add' u v := by
    funext p
    simp only [Pi.add_apply]
    split
    · simp [mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' r w := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · simp [Finset.mul_sum, mul_left_comm]
    · simp

def coulterDoIdentityVector {K : Type*} [Zero K] [One K] (k : ℕ) : CoulterDoMatching k → K :=
  fun p => if p = coulterDoIdentityMatching k then 1 else 0

/-- The orbit of the identity basis vector under the generated unital algebra. -/
noncomputable def coulterDoOrbit {K : Type*} [CommRing K] (b : K) (k : ℕ) : Set (CoulterDoMatching k → K) :=
  {v | ∃ A ∈ Algebra.adjoin K (Set.range (coulterDoJ b k)), A (coulterDoIdentityVector k) = v}

/-- Coulter–Do Conjecture 5.4(a). -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ k, 1 ≤ k → ∀ m n, 1 ≤ m → m ≤ n → n ≤ k →
    ∀ v ∈ coulterDoOrbit (RatFunc.X : RatFunc ℂ) k,
      coulterDoJ RatFunc.X k m (coulterDoJ RatFunc.X k n v) =
      coulterDoJ RatFunc.X k n (coulterDoJ RatFunc.X k m v)
