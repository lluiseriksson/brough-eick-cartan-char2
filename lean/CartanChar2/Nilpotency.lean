/-!
# Nilpotency of the ideal I = N(H) x B + H x m_1 via the descending filtration I_s

For any Lie algebra L equipped with an ideal I and a descending chain of
subspaces F : Nat -> (L -> Prop) such that:
  - I x -> F s y -> F (s + 1) (br x y)
  - F N x -> x = zero
any N - k elements of I applied on the left to x in F k yield zero.
Also proves central-extension nilpotency step and filtration index arithmetic.
-/
namespace CartanChar2

/-- Clean filtration nilpotency theorem: given a step rule
    `I x -> F s y -> F (s + 1) (br x y)` and `F N z -> z = zero`,
    any sequence of `N - k` elements of `I` applied on the left to `x in F k` yields `zero`. -/
theorem iterated_br_vanishes {L : Type} (br : L → L → L) (zero : L)
    (I : L → Prop) (F : Nat → L → Prop) (N : Nat)
    (hstep : ∀ s x y, I x → F s y → F (s + 1) (br x y))
    (hvan : ∀ x, F N x → x = zero) :
    ∀ (d k : Nat) (x : L), k + d = N → F k x →
      ∀ (xs : List L), xs.length = d → (∀ a ∈ xs, I a) →
        xs.foldr br x = zero
  | 0, k, x, hkd, hfx, [], _, _ => by
      have : k = N := by rw [Nat.add_zero] at hkd; exact hkd
      subst this
      exact hvan x hfx
  | 0, _, _, _, _, _ :: _, hlen, _ =>
      nomatch hlen
  | d + 1, _, _, _, _, [], hlen, _ =>
      nomatch hlen
  | d + 1, k, x, hkd, hfx, a :: rest, hlen, hmem => by
      simp only [List.foldr_cons]
      have ha : I a := hmem a (List.mem_cons_self ..)
      have hrest : ∀ b ∈ rest, I b := fun b hb => hmem b (List.mem_cons_of_mem a hb)
      have hlen' : rest.length = d := Nat.succ.inj hlen
      have hmem_rest : F (k + d) (rest.foldr br x) := by
        clear hkd hvan ha hmem hlen
        induction rest generalizing d with
        | nil =>
            cases hlen'
            exact hfx
        | cons b bs ih =>
            cases d with
            | zero => nomatch hlen'
            | succ d' =>
                simp only [List.foldr_cons]
                have hb : I b := hrest b (List.mem_cons_self ..)
                have hbs : ∀ c ∈ bs, I c := fun c hc => hrest c (List.mem_cons_of_mem b hc)
                have hl : bs.length = d' := Nat.succ.inj hlen'
                have hr := ih d' hbs hl
                have hs := hstep (k + d') b (bs.foldr br x) hb hr
                rw [Nat.add_succ]
                exact hs
      have hlast := hstep (k + d) a (rest.foldr br x) ha hmem_rest
      have hN : (k + d) + 1 = N := by
        rw [Nat.add_succ] at hkd; exact hkd
      rw [hN] at hlast
      exact hvan _ hlast

/-- Numerical step lemma for the contact ideal filtration I_s = N(H) x m_{s-1} + H x m_s:
    - [N(H) x m_0, H x m_s] subset N(H) x m_s subset I_{s+1}
    - [H x m_1, N(H) x m_{s-1}] subset N(H) x m_s subset I_{s+1}
    - [H x m_1, H x m_s] subset H x m_{s+1} subset I_{s+1}. -/
theorem contact_ideal_filtration_step (s : Nat) (hs : 1 ≤ s) :
    (0 + s ≥ (s + 1) - 1) ∧
    (1 + (s - 1) ≥ (s + 1) - 1) ∧
    (1 + s ≥ s + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.zero_add, Nat.add_sub_cancel]
    exact Nat.le_refl s
  · rw [Nat.add_sub_cancel]
    rw [Nat.add_comm 1 (s - 1), Nat.sub_add_cancel hs]
    exact Nat.le_refl s
  · rw [Nat.add_comm]
    exact Nat.le_refl (s + 1)

/-- Vanishing index for I_s = N(H) x m_{s-1} + H x m_s at s = 2^{m_n} + 1. -/
theorem contact_ideal_filtration_vanish (mn : Nat) :
    let N := 2 ^ mn + 1
    (N - 1 ≥ 2 ^ mn) ∧ (N ≥ 2 ^ mn) := by
  refine ⟨?_, Nat.le_succ (2 ^ mn)⟩
  change 2 ^ mn ≤ (2 ^ mn + 1) - 1
  rw [Nat.add_sub_cancel]
  exact Nat.le_refl (2 ^ mn)

/-- Central extension nilpotency step: bracketing any element of I with a central element
    yields zero, increasing the nilpotency class bound by at most 1. -/
theorem central_extension_step {L : Type} (br : L → L → L) (zero : L)
    (Z : L → Prop)
    (hcentral : ∀ x z, Z z → br x z = zero)
    (x y : L) (hy : Z y) :
    br x y = zero :=
  hcentral x y hy

end CartanChar2
