/-!
# Lucas mod-2, Chu-Vandermonde, and divided-power identities (Pure Init)

All-dimension, all-parameter arithmetic foundations for the resolution of
the Brough-Eick (2015) conjectures on Cartan-type Lie algebras in char 2.
-/
namespace CartanChar2

/-- Pure-Init binomial coefficient C(n, k). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      rw [choose_succ_succ,
          choose_eq_zero_of_lt n k (by omega),
          choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem choose_self : ∀ (n : Nat), choose n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega)]

theorem choose_one_right : ∀ (n : Nat), choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [choose_succ_succ, choose_zero_right, choose_one_right n, Nat.add_comm]

/-- Binomial symmetry in Pure Init. -/
theorem choose_symm : ∀ (n k : Nat), k ≤ n → choose n (n - k) = choose n k
  | 0, 0, _ => rfl
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, 0, _ => by
      simp [choose_self, choose_zero_right]
  | n + 1, k + 1, h => by
      have hk : k ≤ n := Nat.le_of_succ_le_succ h
      cases Nat.eq_or_lt_of_le hk with
      | inl heq =>
          subst heq
          simp [choose_self, choose_zero_right]
      | inr hlt =>
          have hsub : n - k = (n - (k + 1)) + 1 := by omega
          rw [show n + 1 - (k + 1) = n - k by omega, hsub, choose_succ_succ]
          rw [choose_symm n (k + 1) hlt]
          rw [← hsub, choose_symm n k hk]
          rw [choose_succ_succ n k, Nat.add_comm]

/-- Central binomial coefficient C(2a, a) is even for every a >= 1. -/
theorem choose_two_mul_self_mod2 (a : Nat) (ha : 1 ≤ a) :
    choose (2 * a) a % 2 = 0 := by
  cases a with
  | zero => omega
  | succ k =>
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, choose_succ_succ (2 * k + 1) k]
      have hsym : choose (2 * k + 1) (k + 1) = choose (2 * k + 1) k := by
        have : (2 * k + 1) - k = k + 1 := by omega
        rw [← this]
        exact choose_symm (2 * k + 1) k (by omega)
      rw [hsym]
      omega

/-- Partial Chu-Vandermonde sum sum_{s=0}^{k} C(u, s) * C(v, a - s). -/
def vanderSum (u v a : Nat) : Nat → Nat
  | 0 => choose u 0 * choose v a
  | s + 1 =>
      vanderSum u v a s +
      (if s + 1 ≤ a then choose u (s + 1) * choose v (a - (s + 1)) else 0)

theorem vanderSum_step (u v a : Nat) : ∀ k : Nat,
    vanderSum (u + 1) v a (k + 1) =
      vanderSum u v a (k + 1) +
      (if 1 ≤ a then vanderSum u v (a - 1) k else 0)
  | 0 => by
      simp only [vanderSum, choose_zero_right, Nat.one_mul]
      cases a with
      | zero => simp
      | succ a' =>
          simp only [Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.add_sub_cancel,
            choose_succ_succ u 0, choose_zero_right]
          rw [Nat.add_mul, Nat.one_mul]
          omega
  | k + 1 => by
      have ih := vanderSum_step u v a k
      change (vanderSum (u + 1) v a (k + 1) +
        (if k + 1 + 1 ≤ a then choose (u + 1) (k + 1 + 1) * choose v (a - (k + 1 + 1)) else 0)) =
        (vanderSum u v a (k + 1) +
        (if k + 1 + 1 ≤ a then choose u (k + 1 + 1) * choose v (a - (k + 1 + 1)) else 0)) +
        (if 1 ≤ a then vanderSum u v (a - 1) k +
          (if k + 1 ≤ a - 1 then choose u (k + 1) * choose v (a - 1 - (k + 1)) else 0) else 0)
      rw [ih]
      cases a with
      | zero =>
          simp
      | succ a' =>
          change (vanderSum u v (a' + 1) (k + 1) + vanderSum u v a' k +
              (if k + 1 + 1 ≤ a' + 1 then choose (u + 1) (k + 1 + 1) * choose v (a' + 1 - (k + 1 + 1)) else 0)) =
            (vanderSum u v (a' + 1) (k + 1) +
              (if k + 1 + 1 ≤ a' + 1 then choose u (k + 1 + 1) * choose v (a' + 1 - (k + 1 + 1)) else 0)) +
            (vanderSum u v a' k +
              (if k + 1 ≤ a' then choose u (k + 1) * choose v (a' - (k + 1)) else 0))
          by_cases hk : k + 1 ≤ a'
          · have hk' : k + 1 + 1 ≤ a' + 1 := by omega
            simp only [hk, hk', ↓reduceIte, choose_succ_succ u (k + 1)]
            rw [show a' + 1 - (k + 1 + 1) = a' - (k + 1) by omega, Nat.add_mul]
            omega
          · have hk' : ¬ (k + 1 + 1 ≤ a' + 1) := by omega
            simp only [hk, hk', ↓reduceIte]
            omega

theorem vanderSum_top_eq (u v a : Nat) :
    vanderSum u v a (u + 1) = vanderSum u v a u := by
  have h : choose u (u + 1) = 0 := choose_eq_zero_of_lt u (u + 1) (by omega)
  simp only [vanderSum, h, Nat.zero_mul]
  by_cases ha : u + 1 ≤ a <;> simp [ha]

/-- Full Chu-Vandermonde identity for all u, v, a : Nat. -/
theorem vandermonde_nat : ∀ (u v a : Nat), vanderSum u v a u = choose (u + v) a
  | 0, v, a => by
      simp [vanderSum, choose_zero_right]
  | u + 1, v, a => by
      rw [vanderSum_step u v a u, vanderSum_top_eq u v a, vandermonde_nat u v a]
      cases a with
      | zero =>
          simp [choose_zero_right]
      | succ a' =>
          simp only [Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.add_sub_cancel]
          rw [vandermonde_nat u v a']
          have hidx : u + 1 + v = (u + v) + 1 := by omega
          rw [hidx, choose_succ_succ (u + v) a']
          omega

/-- Chu-Vandermonde modulo 2. -/
theorem vandermonde_mod2 (u v a : Nat) :
    vanderSum u v a u % 2 = choose (u + v) a % 2 := by
  rw [vandermonde_nat u v a]

/-- Lucas mod-2 doubling identities. -/
theorem lucas_even_even : ∀ (n k : Nat),
    choose (2 * n) (2 * k) % 2 = choose n k % 2
  | 0, 0 => rfl
  | 0, k + 1 => by
      rw [choose_eq_zero_of_lt 0 (2 * (k + 1)) (by omega),
          choose_eq_zero_of_lt 0 (k + 1) (by omega)]
  | n + 1, 0 => by
      simp [choose_zero_right]
  | n + 1, k + 1 => by
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have h3 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1, h2, choose_succ_succ (2 * n + 1) (2 * k + 1)]
      rw [choose_succ_succ (2 * n) (2 * k), choose_succ_succ (2 * n) (2 * k + 1)]
      rw [h3]
      have ih1 := lucas_even_even n k
      have ih2 := lucas_even_even n (k + 1)
      rw [choose_succ_succ n k]
      omega

theorem lucas_even_odd : ∀ (n k : Nat),
    choose (2 * n) (2 * k + 1) % 2 = 0
  | 0, k => by
      rw [choose_eq_zero_of_lt 0 (2 * k + 1) (by omega)]
  | n + 1, k => by
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h1, choose_succ_succ (2 * n + 1) (2 * k)]
      cases k with
      | zero =>
          simp only [Nat.mul_zero, choose_zero_right]
          rw [choose_succ_succ (2 * n) 0, choose_zero_right, choose_one_right]
          omega
      | succ k' =>
          have hk1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
          have hchoose : choose (2 * n + 1) (2 * (k' + 1)) =
              choose (2 * n) (2 * k' + 1) + choose (2 * n) (2 * (k' + 1)) := by
            rw [hk1, choose_succ_succ (2 * n) (2 * k' + 1), ← hk1]
          have hchoose2 : choose (2 * n + 1) (2 * (k' + 1) + 1) =
              choose (2 * n) (2 * (k' + 1)) + choose (2 * n) (2 * (k' + 1) + 1) :=
            choose_succ_succ (2 * n) (2 * (k' + 1))
          rw [show 2 * (k' + 1) + 1 = 2 * (k' + 1) + 1 from rfl]
          rw [show choose (2 * n + 1) (2 * (k' + 1)) + choose (2 * n + 1) (2 * (k' + 1) + 1) =
              (choose (2 * n) (2 * k' + 1) + choose (2 * n) (2 * (k' + 1))) +
              (choose (2 * n) (2 * (k' + 1)) + choose (2 * n) (2 * (k' + 1) + 1)) by rw [hchoose, hchoose2]]
          have ih1 := lucas_even_odd n k'
          have ih2 := lucas_even_odd n (k' + 1)
          omega

theorem lucas_odd_even (n k : Nat) :
    choose (2 * n + 1) (2 * k) % 2 = choose n k % 2 := by
  cases k with
  | zero => simp [choose_zero_right]
  | succ k' =>
      have hk : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [hk, choose_succ_succ (2 * n) (2 * k' + 1), ← hk]
      have h1 := lucas_even_odd n k'
      have h2 := lucas_even_even n (k' + 1)
      omega

theorem lucas_odd_odd (n k : Nat) :
    choose (2 * n + 1) (2 * k + 1) % 2 = choose n k % 2 := by
  rw [choose_succ_succ (2 * n) (2 * k)]
  have h1 := lucas_even_even n k
  have h2 := lucas_even_odd n k
  omega

/-- Key overflow vanishing theorem (Lucas mod 2):
    If a < 2^m, b < 2^m, and 2^m <= a + b, then C(a + b, a) = 0 (mod 2). -/
theorem lucas_overflow_mod2 : ∀ (m a b : Nat),
    a < 2 ^ m → b < 2 ^ m → 2 ^ m ≤ a + b → choose (a + b) a % 2 = 0
  | 0, a, b, ha, hb, hsum => by
      simp at ha hb hsum
      omega
  | m + 1, a, b, ha, hb, hsum => by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ]; omega
      rw [hp] at ha hb hsum
      let qa := a / 2
      let qb := b / 2
      have haq : qa < 2 ^ m := by omega
      have hbq : qb < 2 ^ m := by omega
      have har : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hbr : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases har with ha0 | ha1 <;> rcases hbr with hb0 | hb1
      · have hsumq : 2 ^ m ≤ qa + qb := by omega
        have h1 : a + b = 2 * (qa + qb) := by omega
        have h2 : a = 2 * qa := by omega
        rw [h1, h2, lucas_even_even]
        exact lucas_overflow_mod2 m qa qb haq hbq hsumq
      · have hsumq : 2 ^ m ≤ qa + qb := by omega
        have h1 : a + b = 2 * (qa + qb) + 1 := by omega
        have h2 : a = 2 * qa := by omega
        rw [h1, h2, lucas_odd_even]
        exact lucas_overflow_mod2 m qa qb haq hbq hsumq
      · have hsumq : 2 ^ m ≤ qa + qb := by omega
        have h1 : a + b = 2 * (qa + qb) + 1 := by omega
        have h2 : a = 2 * qa + 1 := by omega
        rw [h1, h2, lucas_odd_odd]
        exact lucas_overflow_mod2 m qa qb haq hbq hsumq
      · have h1 : a + b = 2 * (qa + qb + 1) := by omega
        have h2 : a = 2 * qa + 1 := by omega
        rw [h1, h2]
        exact lucas_even_odd (qa + qb + 1) qa

/-- Combined coefficient law for Y_n^{(a)} * Y_n^{(b)} in A(2r+1, m) (char 2). -/
theorem contact_yn_overflow_coeff_zero (m a b u : Nat)
    (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hsum : 2 ^ m ≤ a + b) (hu : u ≤ a + b) :
    vanderSum u (a + b - u) a u % 2 = 0 := by
  rw [vandermonde_mod2, show u + (a + b - u) = a + b by omega]
  exact lucas_overflow_mod2 m a b ha hb hsum

/-- Exact matching of index bounds for the telescoping sum tilde_D_{j'}(Y_n^{(k)}) = 0. -/
theorem contact_telescope_bound (k r : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    min k r - 1 = min (k - 1) (r - 1) := by
  omega

/-- For k >= 1, r >= 1, either both sums cancel identically or only the t = r term remains. -/
theorem contact_telescope_cases (k r : Nat) (_hk : 1 ≤ k) (_hr : 1 ≤ r) :
    (min (k - 1) r = min (k - 1) (r - 1)) ∨
    (min (k - 1) r = r ∧ min (k - 1) (r - 1) = r - 1) := by
  by_cases h : k - 1 < r
  · left
    exact Nat.le_antisymm
      (Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_left _ _) (Nat.le_sub_one_of_lt h)⟩)
      (Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le r 1)⟩)
  · right
    have hrk : r ≤ k - 1 := Nat.le_of_not_lt h
    exact ⟨Nat.min_eq_right hrk, Nat.min_eq_right (Nat.le_trans (Nat.sub_le r 1) hrk)⟩

/-- Divided power non-top parity: 2 * a_i != 2^{m_i} - 1 for all m_i >= 1. -/
theorem two_mul_ne_pow2_sub1 (a m : Nat) (hm : 1 ≤ m) :
    2 * a ≠ 2 ^ m - 1 := by
  have hmod : 2 ^ m % 2 = 0 := by
    cases m with
    | zero => omega
    | succ m' => rw [Nat.pow_succ]; omega
  have hp : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  omega

/-- Divided power non-constant parity: 2 * a_j - 1 != 0 for all a_j >= 1. -/
theorem two_mul_sub1_ne_zero (a : Nat) (ha : 1 ≤ a) :
    2 * a - 1 ≠ 0 := by
  omega

/-- Parity of top exponent tau_i = 2^{m_i} - 1 is always odd (1 mod 2). -/
theorem tau_odd (m : Nat) (hm : 1 ≤ m) :
    (2 ^ m - 1) % 2 = 1 := by
  cases m with
  | zero => omega
  | succ m' =>
      rw [Nat.pow_succ]
      have : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by omega)
      omega

end CartanChar2
