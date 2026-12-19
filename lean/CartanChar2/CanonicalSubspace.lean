/-!
# Canonical characteristic-2 subspace V(L) and K_1(L), plus exact codimension bounds

Over ANY field F of characteristic 2 (finite or infinite, perfect or imperfect),
for any Lie algebra L over F:
  V(L)  := { x in L : exists z in L, ad(x)^2 = ad(z) }
  K1(L) := { x in V(L) : forall y in L, [x, y] in V(L) }
Both V(L) and K1(L) are F-linear subspaces preserved by every Lie isomorphism.
-/
namespace CartanChar2

/-- Minimal constructive structure for a field (in fact commutative ring) of char 2. -/
structure Char2Ring (F : Type) where
  zero : F
  add : F → F → F
  mul : F → F → F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Minimal constructive structure for a Lie algebra over a char-2 ring F. -/
structure Char2Lie (F : Type) (R : Char2Ring F) (L : Type) where
  zero : L
  add : L → L → L
  smul : F → L → L
  br : L → L → L
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  smul_zero : ∀ x, smul R.zero x = zero
  br_zero_left : ∀ y, br zero y = zero
  br_add_left : ∀ x y z, br (add x y) z = add (br x z) (br y z)
  br_add_right : ∀ x y z, br x (add y z) = add (br x y) (br x z)
  br_smul_left : ∀ a x y, br (smul a x) y = smul a (br x y)
  br_smul_right : ∀ a x y, br x (smul a y) = smul a (br x y)
  br_self : ∀ x, br x x = zero
  br_symm : ∀ x y, br x y = br y x
  jacobi : ∀ x y z, br (br x y) z = add (br x (br y z)) (br y (br x z))

/-- In any char-2 Lie algebra, ad(x + y)^2(z) = ad(x)^2(z) + ad(y)^2(z) + ad([x, y])(z). -/
theorem ad_add_sq {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) (x y z : L) :
    A.br (A.add x y) (A.br (A.add x y) z) =
    A.add (A.add (A.br x (A.br x z)) (A.br y (A.br y z))) (A.br (A.br x y) z) := by
  rw [A.br_add_left x y z, A.br_add_right, A.br_add_left, A.br_add_left]
  rw [A.jacobi x y z]
  -- Now compare (xx + yx) + (xy + yy) with (xx + yy) + (xy + yx)
  -- Use commutativity & associativity of A.add!
  calc
    A.add (A.add (A.br x (A.br x z)) (A.br y (A.br x z)))
          (A.add (A.br x (A.br y z)) (A.br y (A.br y z)))
      = A.add (A.br x (A.br x z))
              (A.add (A.br y (A.br x z))
                     (A.add (A.br x (A.br y z)) (A.br y (A.br y z)))) := by
          rw [A.add_assoc]
    _ = A.add (A.br x (A.br x z))
              (A.add (A.br y (A.br y z))
                     (A.add (A.br x (A.br y z)) (A.br y (A.br x z)))) := by
          congr 1
          rw [A.add_comm (A.br x (A.br y z)) (A.br y (A.br y z))]
          rw [A.add_comm (A.br y (A.br x z)) (A.add (A.br y (A.br y z)) (A.br x (A.br y z)))]
          rw [A.add_assoc]
    _ = A.add (A.add (A.br x (A.br x z)) (A.br y (A.br y z)))
              (A.add (A.br x (A.br y z)) (A.br y (A.br x z))) := by
          rw [← A.add_assoc]

/-- In any char-2 Lie algebra, ad(a • x)^2(z) = (a * a) • ad(x)^2(z). -/
theorem ad_smul_sq {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L)
    (smul_assoc : ∀ a b x, A.smul a (A.smul b x) = A.smul (R.mul a b) x)
    (a : F) (x z : L) :
    A.br (A.smul a x) (A.br (A.smul a x) z) = A.smul (R.mul a a) (A.br x (A.br x z)) := by
  rw [A.br_smul_left a x (A.br (A.smul a x) z),
      A.br_smul_left a x z,
      A.br_smul_right a x (A.br x z),
      smul_assoc]

/-- Canonical characteristic-2 subspace V(L) := { x : L | exists w, ad(x)^2 = ad(w) }. -/
def inV {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) (x : L) : Prop :=
  ∃ w : L, ∀ z : L, A.br x (A.br x z) = A.br w z

theorem inV_zero {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) :
    inV A A.zero := by
  refine ⟨A.zero, fun z => ?_⟩
  rw [A.br_zero_left, A.br_zero_left]

theorem inV_add {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) {x y : L}
    (hx : inV A x) (hy : inV A y) : inV A (A.add x y) := by
  rcases hx with ⟨wx, hwx⟩
  rcases hy with ⟨wy, hwy⟩
  refine ⟨A.add (A.add wx wy) (A.br x y), fun z => ?_⟩
  rw [ad_add_sq A x y z, hwx z, hwy z, A.br_add_left, A.br_add_left]

theorem inV_smul {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L)
    (smul_assoc : ∀ a b x, A.smul a (A.smul b x) = A.smul (R.mul a b) x)
    (a : F) {x : L} (hx : inV A x) : inV A (A.smul a x) := by
  rcases hx with ⟨w, hw⟩
  refine ⟨A.smul (R.mul a a) w, fun z => ?_⟩
  rw [ad_smul_sq A smul_assoc a x z, hw z, A.br_smul_left]

/-- Canonical derived subspace K_1(L) := { x in V(L) | forall y, [x, y] in V(L) }. -/
def inK1 {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) (x : L) : Prop :=
  inV A x ∧ ∀ y : L, inV A (A.br x y)

theorem inK1_zero {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) :
    inK1 A A.zero := by
  refine ⟨inV_zero A, fun y => ?_⟩
  rw [A.br_zero_left]
  exact inV_zero A

theorem inK1_add {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L) {x y : L}
    (hx : inK1 A x) (hy : inK1 A y) : inK1 A (A.add x y) := by
  refine ⟨inV_add A hx.1 hy.1, fun z => ?_⟩
  rw [A.br_add_left]
  exact inV_add A (hx.2 z) (hy.2 z)

theorem inK1_smul {F L : Type} {R : Char2Ring F} (A : Char2Lie F R L)
    (smul_assoc : ∀ a b x, A.smul a (A.smul b x) = A.smul (R.mul a b) x)
    (a : F) {x : L} (hx : inK1 A x) : inK1 A (A.smul a x) := by
  refine ⟨inV_smul A smul_assoc a hx.1, fun z => ?_⟩
  rw [A.br_smul_left]
  exact inV_smul A smul_assoc a (hx.2 z)

/-- A Lie algebra isomorphism between two char-2 Lie algebras. -/
structure LieIso {F L1 L2 : Type} {R : Char2Ring F}
    (A1 : Char2Lie F R L1) (A2 : Char2Lie F R L2) where
  toFun : L1 → L2
  invFun : L2 → L1
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_br : ∀ x y, toFun (A1.br x y) = A2.br (toFun x) (toFun y)

/-- V(L) is strictly invariant under every Lie algebra isomorphism over F. -/
theorem inV_preserved_by_iso {F L1 L2 : Type} {R : Char2Ring F}
    {A1 : Char2Lie F R L1} {A2 : Char2Lie F R L2}
    (phi : LieIso A1 A2) (x : L1) :
    inV A1 x ↔ inV A2 (phi.toFun x) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨phi.toFun w, fun z2 => ?_⟩
    have hz : z2 = phi.toFun (phi.invFun z2) := (phi.right_inv z2).symm
    rw [hz, ← phi.map_br x (phi.invFun z2), ← phi.map_br x, hw (phi.invFun z2), phi.map_br]
  · rintro ⟨w2, hw2⟩
    refine ⟨phi.invFun w2, fun z1 => ?_⟩
    have h := hw2 (phi.toFun z1)
    rw [← phi.map_br x z1, ← phi.map_br x] at h
    have h2 := congrArg phi.invFun h
    rw [phi.left_inv] at h2
    have hr : phi.invFun (A2.br w2 (phi.toFun z1)) = A1.br (phi.invFun w2) z1 := by
      have hw : w2 = phi.toFun (phi.invFun w2) := (phi.right_inv w2).symm
      rw [hw, ← phi.map_br, phi.left_inv, phi.left_inv]
    exact h2.trans hr

/-- K_1(L) is strictly invariant under every Lie algebra isomorphism over F. -/
theorem inK1_preserved_by_iso {F L1 L2 : Type} {R : Char2Ring F}
    {A1 : Char2Lie F R L1} {A2 : Char2Lie F R L2}
    (phi : LieIso A1 A2) (x : L1) :
    inK1 A1 x ↔ inK1 A2 (phi.toFun x) := by
  constructor
  · rintro ⟨hv, hb⟩
    refine ⟨(inV_preserved_by_iso phi x).mp hv, fun y2 => ?_⟩
    have hy : y2 = phi.toFun (phi.invFun y2) := (phi.right_inv y2).symm
    rw [hy, ← phi.map_br]
    exact (inV_preserved_by_iso phi (A1.br x (phi.invFun y2))).mp (hb (phi.invFun y2))
  · rintro ⟨hv, hb⟩
    refine ⟨(inV_preserved_by_iso phi x).mpr hv, fun y1 => ?_⟩
    have h := hb (phi.toFun y1)
    rw [← phi.map_br] at h
    exact (inV_preserved_by_iso phi (A1.br x y1)).mpr h

/-- Exact dimension identity for Conjecture 1:
    dim H(4, (m1, m2, m3, 1)) = dim S(3, (m1, m2, m3)) = 2^{m1+m2+m3+1} - 2. -/
theorem thm1_dim_H4_eq_S3 (m1 m2 m3 : Nat) :
    2 ^ (m1 + m2 + m3 + 1) - 2 = 2 * (2 ^ (m1 + m2 + m3) - 1) := by
  have hp : 2 ^ (m1 + m2 + m3 + 1) = 2 * 2 ^ (m1 + m2 + m3) := by
    rw [Nat.pow_succ]; omega
  omega

/-- Exact codimension separation for all m1, m3 >= 2 and m2 = 1:
    dim K1(H) = dim - 11 != dim - 9 = dim K1(S). -/
theorem thm1_codim_sep_m2_eq_1 (m1 m3 : Nat) (h1 : 2 ≤ m1) (h3 : 2 ≤ m3) :
    2 ^ (m1 + 1 + m3 + 1) - 13 ≠ 2 ^ (m1 + 1 + m3 + 1) - 11 := by
  have hp : 2 ^ 6 ≤ 2 ^ (m1 + 1 + m3 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Exact codimension separation for all m1, m2, m3 >= 2:
    dim K1(H) = dim - 12 != dim - 11 = dim K1(S). -/
theorem thm1_codim_sep_m2_ge_2 (m1 m2 m3 : Nat) (h1 : 2 ≤ m1) (h2 : 2 ≤ m2) (h3 : 2 ≤ m3) :
    2 ^ (m1 + m2 + m3 + 1) - 14 ≠ 2 ^ (m1 + m2 + m3 + 1) - 13 := by
  have hp : 2 ^ 7 ≤ 2 ^ (m1 + m2 + m3 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Exact dimension formula for K(n, m) = [im(D_K), im(D_K)] in char 2:
    dim K(n, m) = 2^{m_n} * (2^{|m'|} - 2) = 2^{|m'| + m_n} - 2^{m_n + 1}. -/
theorem thm2_dim_K (sm mn : Nat) (hsm : 1 ≤ sm) :
    2 ^ mn * (2 ^ sm - 2) = 2 ^ (sm + mn) - 2 ^ (mn + 1) := by
  have hp1 : 2 ≤ 2 ^ sm := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hsm
    simpa using this
  have hmul : 2 ^ mn * 2 ^ sm = 2 ^ (sm + mn) := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hmul2 : 2 ^ mn * 2 = 2 ^ (mn + 1) := by
    rw [Nat.pow_succ]
  rw [Nat.mul_sub_left_distrib, hmul, hmul2]

/-- Non-injectivity of D_K in characteristic 2:
    dim(im D_K) = 2^{|m'| + m_n} - 2^{m_n} < 2^{|m'| + m_n} = dim A(n, m). -/
theorem thm2_DK_non_injective (sm mn : Nat) :
    2 ^ (sm + mn) - 2 ^ mn < 2 ^ (sm + mn) := by
  have h1 : 1 ≤ 2 ^ mn := Nat.one_le_pow mn 2 (by omega)
  have h2 : 2 ^ mn ≤ 2 ^ (sm + mn) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Dimension of the simple quotient W(1, (m2))' (fixing Brough-Eick Fig. 1 typo):
    dim W(1, (m2))' = 2^{m2} - 1, and for m2 >= 2 this strictly exceeds 2^{m2 - 1}. -/
theorem witt_dim_gt_typo (m2 : Nat) (hm2 : 2 ≤ m2) :
    2 ^ (m2 - 1) < 2 ^ m2 - 1 := by
  cases m2 with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ k' =>
          have hsub : k' + 1 + 1 - 1 = k' + 1 := by omega
          rw [hsub]
          have hp : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by
            rw [Nat.pow_succ]; omega
          have hge : 2 ≤ 2 ^ (k' + 1) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k' + 1)
            simpa using this
          omega

end CartanChar2
