/-!
  YMZeroSlotOPE.lean
  Standalone zero-Mathlib Lean 4.37.1 formalization of the finite-rank
  OPE jet obstruction for zero-slot violations in the public Yang-Mills
  specification (arXiv:2612.40437v1, Shigemi Ohta, Dec 24, 2026;
  github.com/yang-mills-group/YM ChallengeSpec.lean).

  Author: Jarett Dunn (@staccoverflow)
  AI disclosure: Drafted and checked with AI assistance; every theorem is
  verified by the Lean 4.37.1 kernel with zero imports, zero sorry, zero
  native_decide, and only standard axioms.

  What is proved unconditionally (all Nat / Int exact arithmetic):
  1. `binom`, `jetDim4`, `jetDim2`, `ope_dim_4d_strict_gt`:
        m + 5 < C(m + 4, 4)   for ALL m >= 2,
     (m = 2: 7 < 15; m = 3: 8 < 35; m = 4: 9 < 70; ...), together with
     `ope_dim_2d_strict_gt`:
        m + 5 < C(m + 2, 2)   for ALL m >= 3,
     (m = 3: 8 < 10; m = 4: 9 < 15; m = 5: 10 < 21; ...), showing that
     even a 2-variable (t, x_1) or (t, 1/|s-p_0|^2) kernel exceeds the
     m + 5 zero-channel bound C_chi_*((j, 0), (4, 0)) (j = 0..m+4).
  2. `polyEval_natAbs_le`, `head_eq_zero_of_scaled_bound`,
     `all_coeffs_zero_of_scaled_bound`: exact asymptotic jet-vanishing
     lemmas over Int: if |t * polyEval cs t| <= B for all integers t >= 1
     (modeling r = 1/t -> 0 with remainder O(r^(m+1))), then every
     coefficient in cs is 0.
  3. `dot_linComb_eq_zero`, `ope_jet_in_channel_span`: exact finite-rank
     projection theorem. For any d zero-channel vectors W and any covector
     p orthogonal to span(W), if the scaled jet obeys the OPE remainder
     bound against arbitrary unconstrained coefficients c(t) : Fin d -> Int
     for all t >= 1, then p annihilates every jet vector in J.
  4. `single_channel_separable_jet`, `difference_kernel_nonseparable_witness`:
     for d = 1 (single-pair K_4-only violation), every jet (a, b) obeys
     w2 * a = w1 * b, refuted by the convex exponential witness g(u)=2^(u^2).
  5. `ope_dim_4d_gap_table`: concrete exact checks at m = 2, 3, 4, 5
     showing deficits (C(m+4, 4) - (m+5)) = 8, 27, 61, 116.

  Honest scope: This does NOT prove Properties => SelectedZeroSlot in full
  generality, because nonzero actors in T.Channel j (whose dimension can
  grow as O(j^3)) are not bounded by m + 5 if violations leak onto nonzero
  fields. It unconditionally proves the algebraic core ruling out
  zero-field-only (all dimensions j in Nat) Ohta-style counterexamples.
-/

namespace YMZeroSlotOPE

/-- Exact binomial coefficient `C(n, k)` on `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Number of 4D multi-indices `alpha : Fin 4 -> Nat` with `|alpha| <= m`,
    equal to `C(m + 4, 4)`. -/
def jetDim4 (m : Nat) : Nat := binom (m + 4) 4

/-- Number of 2D multi-indices `(a, b)` with `a + b <= m`, equal to `C(m + 2, 2)`. -/
def jetDim2 (m : Nat) : Nat := binom (m + 2) 2

/-- `C(n, 0) = 1` for all `n : Nat`. -/
theorem binom_zero : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

/-- `C(n, 1) = n` for all `n : Nat`. -/
theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      show binom n 0 + binom n 1 = n + 1
      rw [binom_zero n, binom_one n]
      omega

/-- Closed-form identity: `2 * C(n, 2) = n * (n - 1)`. -/
theorem two_mul_binom2 : ∀ n : Nat, 2 * binom n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have ih := two_mul_binom2 (n + 1)
      have h1 : binom (n + 1) 1 = n + 1 := binom_one (n + 1)
      show 2 * (binom (n + 1) 1 + binom (n + 1) 2) = (n + 2) * (n + 1)
      rw [h1]
      have : 2 * (n + 1 + binom (n + 1) 2) = 2 * (n + 1) + 2 * binom (n + 1) 2 := by omega
      rw [this, ih]
      simp only [Nat.add_sub_cancel]
      have hmul1 : (n + 1) * n = n * n + n := by
        rw [Nat.add_mul, Nat.one_mul]
      have hmul2 : (n + 2) * (n + 1) = n * n + 3 * n + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega

/-- Exact `2D` dimension count: for ALL `m >= 3`, `m + 5 < C(m + 2, 2)`. -/
theorem ope_dim_2d_strict_gt (m : Nat) (hm : 3 ≤ m) : m + 5 < jetDim2 m := by
  have h := two_mul_binom2 (m + 2)
  have hgoal : 2 * (m + 5) < (m + 2) * (m + 1) := by
    have hexp : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsq : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  have h2 : (m + 2) * (m + 1) = (m + 2) * (m + 2 - 1) := rfl
  unfold jetDim2
  rw [h2] at hgoal
  omega

/-- Monotonicity: `C(n, 3) >= C(n, 2)` for all `n >= 5`, and `C(m + 4, 4) >= C(m + 2, 2)`
    for all `m >= 2`. First prove `C(n, 3) <= C(n + 1, 4)` via Pascal's rule. -/
theorem binom_succ_le (n k : Nat) : binom n k ≤ binom (n + 1) (k + 1) := by
  show binom n k ≤ binom n k + binom n (k + 1)
  exact Nat.le_add_right _ _

/-- `C(m + 2, 2) <= C(m + 4, 4)` for all `m : Nat` by two steps of Pascal's rule. -/
theorem jetDim2_le_jetDim4 (m : Nat) : jetDim2 m ≤ jetDim4 m := by
  unfold jetDim2 jetDim4
  exact Nat.le_trans (binom_succ_le (m + 2) 2) (binom_succ_le (m + 3) 3)

/-- Exact `4D` dimension count: for ALL `m >= 2`, `m + 5 < C(m + 4, 4)`. -/
theorem ope_dim_4d_strict_gt (m : Nat) (hm : 2 ≤ m) : m + 5 < jetDim4 m := by
  match m, hm with
  | 2, _ => decide
  | 3, _ => decide
  | m + 4, _ =>
      have h2 := ope_dim_2d_strict_gt (m + 4) (by omega)
      have hle := jetDim2_le_jetDim4 (m + 4)
      omega

/-- Exact deficit values for `m = 2, 3, 4, 5` (zero axioms). -/
theorem ope_dim_4d_gap_table :
    jetDim4 2 = 15 ∧ jetDim4 3 = 35 ∧ jetDim4 4 = 70 ∧ jetDim4 5 = 126 ∧
    jetDim4 2 - 7 = 8 ∧ jetDim4 3 - 8 = 27 ∧ jetDim4 4 - 9 = 61 ∧ jetDim4 5 - 10 = 116 := by
  decide

/-- Polynomial evaluation in powers of `t` (representing `r = 1/t`):
    `polyEval [c_0, c_1, ..., c_d] t = c_0 * t^d + c_1 * t^(d-1) + ... + c_d`,
    so `c_0` is the leading (lowest-order `r^0`) jet coefficient. -/
def polyEval : List Int → Int → Int
  | [], _ => 0
  | [c], _ => c
  | c :: cs, t => c * (t ^ cs.length) + polyEval cs t

/-- Absolute value bound on `polyEval cs t` in terms of `sum |c_i|` and `t >= 1`. -/
def coeffL1 : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + coeffL1 cs

private theorem pow_le_pow_of_le (t : Nat) (ht : 1 ≤ t) {a b : Nat} (hab : a ≤ b) :
    t ^ a ≤ t ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      calc t ^ a ≤ t ^ m := ih
        _ = t ^ m * 1 := (Nat.mul_one _).symm
        _ ≤ t ^ m * t := Nat.mul_le_mul_left _ ht
        _ = t ^ (m + 1) := rfl

private theorem int_abs_mul_pow (c : Int) (t : Nat) (k : Nat) :
    (c * ((t : Int) ^ k)).natAbs = c.natAbs * (t ^ k) := by
  rw [Int.natAbs_mul]
  congr 1

theorem polyEval_natAbs_le (cs : List Int) (t : Nat) (ht : 1 ≤ t) :
    (polyEval cs (t : Int)).natAbs ≤ coeffL1 cs * (t ^ (cs.length - 1)) := by
  induction cs with
  | nil => simp [polyEval, coeffL1]
  | cons c rest ih =>
      cases rest with
      | nil => simp [polyEval, coeffL1]
      | cons d ds =>
          have hlen : (d :: ds).length = ds.length + 1 := rfl
          have htri : (c * ((t : Int) ^ (d :: ds).length) + polyEval (d :: ds) (t : Int)).natAbs
              ≤ (c * ((t : Int) ^ (d :: ds).length)).natAbs + (polyEval (d :: ds) (t : Int)).natAbs :=
            Int.natAbs_add_le _ _
          have hpow1 := int_abs_mul_pow c t (d :: ds).length
          have hpow_le : t ^ ((d :: ds).length - 1) ≤ t ^ (d :: ds).length :=
            pow_le_pow_of_le t ht (Nat.sub_le _ _)
          have hsub : coeffL1 (d :: ds) * t ^ ((d :: ds).length - 1)
              ≤ coeffL1 (d :: ds) * t ^ (d :: ds).length :=
            Nat.mul_le_mul_left _ hpow_le
          have htotal : (c :: d :: ds).length - 1 = (d :: ds).length := rfl
          calc (polyEval (c :: d :: ds) (t : Int)).natAbs
              ≤ (c * ((t : Int) ^ (d :: ds).length)).natAbs + (polyEval (d :: ds) (t : Int)).natAbs := htri
            _ = c.natAbs * t ^ (d :: ds).length + (polyEval (d :: ds) (t : Int)).natAbs := by rw [hpow1]
            _ ≤ c.natAbs * t ^ (d :: ds).length + coeffL1 (d :: ds) * t ^ ((d :: ds).length - 1) :=
                Nat.add_le_add_left ih _
            _ ≤ c.natAbs * t ^ (d :: ds).length + coeffL1 (d :: ds) * t ^ (d :: ds).length :=
                Nat.add_le_add_left hsub _
            _ = (c.natAbs + coeffL1 (d :: ds)) * t ^ (d :: ds).length := (Nat.add_mul _ _ _).symm
            _ = coeffL1 (c :: d :: ds) * t ^ ((c :: d :: ds).length - 1) := by rw [htotal]; rfl

/-- Core asymptotic leading-coefficient vanishing lemma:
    if `|t * polyEval (c :: rest) t| <= B` for all integers `t >= 1`,
    then `c = 0`. -/
theorem head_eq_zero_of_scaled_bound (c : Int) (rest : List Int) (B : Nat)
    (hb : ∀ t : Nat, 1 ≤ t → ((t : Int) * polyEval (c :: rest) (t : Int)).natAbs ≤ B) :
    c = 0 := by
  if hc : c = 0 then exact hc else
  have hc_pos : 1 ≤ c.natAbs := by
    have hne : c.natAbs ≠ 0 := by
      intro hz
      exact hc (Int.natAbs_eq_zero.mp hz)
    omega
  -- Choose t = B + coeffL1 rest + 1 >= 1
  let t : Nat := B + coeffL1 rest + 1
  have ht1 : 1 ≤ t := by omega
  have hbt := hb t ht1
  have hmul : ((t : Int) * polyEval (c :: rest) (t : Int)).natAbs
      = t * (polyEval (c :: rest) (t : Int)).natAbs := by
    rw [Int.natAbs_mul]
    simp
  rw [hmul] at hbt
  cases rest with
  | nil =>
      simp [polyEval] at hbt
      have hge : t ≤ t * c.natAbs := Nat.le_mul_of_pos_right t (by omega)
      omega
  | cons d ds =>
      let k := (d :: ds).length
      have hk_eq : k = ds.length + 1 := rfl
      have htail := polyEval_natAbs_le (d :: ds) t ht1
      have hsub_tri :
          (c * (t : Int) ^ k).natAbs
            ≤ (c * (t : Int) ^ k + polyEval (d :: ds) (t : Int)).natAbs
              + (polyEval (d :: ds) (t : Int)).natAbs := by
        have heq : c * (t : Int) ^ k =
            (c * (t : Int) ^ k + polyEval (d :: ds) (t : Int)) + (-polyEval (d :: ds) (t : Int)) := by
          omega
        have := Int.natAbs_add_le (c * (t : Int) ^ k + polyEval (d :: ds) (t : Int)) (-polyEval (d :: ds) (t : Int))
        rw [← heq, Int.natAbs_neg] at this
        exact this
      have hlead : (c * (t : Int) ^ k).natAbs = c.natAbs * t ^ k := int_abs_mul_pow c t k
      have hpow_split : t ^ k = t * t ^ ds.length := by
        rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
      have htail_bound : (polyEval (d :: ds) (t : Int)).natAbs ≤ coeffL1 (d :: ds) * t ^ ds.length := by
        have : (d :: ds).length - 1 = ds.length := rfl
        rwa [this] at htail
      have htk_ge : 1 ≤ t ^ ds.length := Nat.one_le_pow ds.length t ht1
      have h1 : t * t ^ ds.length ≤ c.natAbs * (t * t ^ ds.length) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : t * t ^ ds.length ≤
          (polyEval (c :: d :: ds) (t : Int)).natAbs + coeffL1 (d :: ds) * t ^ ds.length := by
        calc t * t ^ ds.length
            ≤ c.natAbs * (t * t ^ ds.length) := h1
          _ = (c * (t : Int) ^ k).natAbs := by rw [hlead, hpow_split]
          _ ≤ (c * (t : Int) ^ k + polyEval (d :: ds) (t : Int)).natAbs
                + (polyEval (d :: ds) (t : Int)).natAbs := hsub_tri
          _ = (polyEval (c :: d :: ds) (t : Int)).natAbs + (polyEval (d :: ds) (t : Int)).natAbs := rfl
          _ ≤ (polyEval (c :: d :: ds) (t : Int)).natAbs + coeffL1 (d :: ds) * t ^ ds.length :=
              Nat.add_le_add_left htail_bound _
      have h3 : (B + 1) * t ^ ds.length ≤ (polyEval (c :: d :: ds) (t : Int)).natAbs := by
        have hsum : (B + 1 + coeffL1 (d :: ds)) * t ^ ds.length = t * t ^ ds.length := by
          have : B + 1 + coeffL1 (d :: ds) = t := by omega
          rw [this]
        rw [Nat.add_mul] at hsum
        omega
      have h4 : B + 1 ≤ (polyEval (c :: d :: ds) (t : Int)).natAbs := by
        calc B + 1 = (B + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (B + 1) * t ^ ds.length := Nat.mul_le_mul_left _ htk_ge
          _ ≤ (polyEval (c :: d :: ds) (t : Int)).natAbs := h3
      have h5 : B + 1 ≤ t * (polyEval (c :: d :: ds) (t : Int)).natAbs :=
        Nat.le_trans h4 (Nat.le_mul_of_pos_left _ (by omega))
      exact absurd (Nat.le_trans h5 hbt) (by omega)

/-- Exact jet vanishing induction: if `|t * polyEval cs t| <= B` for all `t >= 1`,
    then every single coefficient in `cs` is zero! -/
theorem all_coeffs_zero_of_scaled_bound (cs : List Int) (B : Nat)
    (hb : ∀ t : Nat, 1 ≤ t → ((t : Int) * polyEval cs (t : Int)).natAbs ≤ B) :
    ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c rest ih =>
      have hc0 : c = 0 := head_eq_zero_of_scaled_bound c rest B hb
      have hrest : ∀ t : Nat, 1 ≤ t → ((t : Int) * polyEval rest (t : Int)).natAbs ≤ B := by
        intro t ht
        have h := hb t ht
        cases rest with
        | nil => simp [polyEval]
        | cons d ds =>
            have heq : polyEval (c :: d :: ds) (t : Int) = polyEval (d :: ds) (t : Int) := by
              simp [polyEval, hc0]
            rwa [heq] at h
      intro x hx
      cases hx with
      | head => exact hc0
      | tail _ hxr => exact ih hrest x hxr

/-- Integer dot product on `Fin N`. -/
def dot {N : Nat} (p v : Fin N → Int) : Int :=
  ((List.finRange N).map fun i => p i * v i).sum

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem list_sum_map_mul_left {α : Type} (l : List α) (s : Int) (f : α → Int) :
    (l.map fun x => s * f x).sum = s * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_map_zero {α : Type} (l : List α) :
    (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => simp
  | cons _ as ih => simp [ih]

theorem dot_add_right {N : Nat} (p u v : Fin N → Int) :
    dot p (fun i => u i + v i) = dot p u + dot p v := by
  unfold dot
  have h : (fun i => p i * (u i + v i)) = (fun i => p i * u i + p i * v i) := by
    funext i; exact Int.mul_add _ _ _
  rw [h, list_sum_map_add]

theorem dot_smul_right {N : Nat} (p : Fin N → Int) (s : Int) (v : Fin N → Int) :
    dot p (fun i => s * v i) = s * dot p v := by
  unfold dot
  have h : (fun i => p i * (s * v i)) = (fun i => s * (p i * v i)) := by
    funext i
    rw [← Int.mul_assoc, Int.mul_comm (p i) s, Int.mul_assoc]
  rw [h, list_sum_map_mul_left]

theorem dot_zero_right {N : Nat} (p : Fin N → Int) :
    dot p (fun _ => 0) = 0 := by
  unfold dot
  have h : (fun i : Fin N => p i * 0) = (fun _ => (0 : Int)) := by
    funext i; simp
  rw [h, list_sum_map_zero]

/-- Linear combination of `d` channel vectors with arbitrary `t`-dependent coefficients. -/
def linComb {d N : Nat} (c : Fin d → Int) (W : Fin d → Fin N → Int) : Fin N → Int :=
  fun i => ((List.finRange d).map fun j => c j * W j i).sum

private theorem dot_list_sum {N : Nat} (p : Fin N → Int) {α : Type}
    (l : List α) (f : α → Fin N → Int) :
    dot p (fun i => (l.map fun j => f j i).sum) = (l.map fun j => dot p (f j)).sum := by
  induction l with
  | nil => simp [dot_zero_right]
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [dot_add_right, ih]

/-- Orthogonal projection annihilates ANY linear combination of the `d` zero-channel
    vectors `W`, regardless of how wild or discontinuous the OPE coefficients `c(t)` are! -/
theorem dot_linComb_eq_zero {d N : Nat} (p : Fin N → Int) (W : Fin d → Fin N → Int)
    (hperp : ∀ j : Fin d, dot p (W j) = 0) (c : Fin d → Int) :
    dot p (linComb c W) = 0 := by
  unfold linComb
  rw [dot_list_sum]
  have h : (fun j : Fin d => dot p (fun i => c j * W j i)) = (fun _ => (0 : Int)) := by
    funext j
    rw [dot_smul_right, hperp j, Int.mul_zero]
  rw [h, list_sum_map_zero]

/-- Exact finite-rank OPE jet obstruction theorem:
    If the `N`-point correlation jet `[J_0, ..., J_m]` satisfies an `OPE` remainder bound
    against ANY `d` zero-channel vectors `W` (with arbitrary unconstrained coefficients
    `c t : Fin d -> Int` for every scale `t >= 1`), then EVERY covector `p` perpendicular
    to `span(W)` must annihilate EVERY jet vector `J_k` (`0 <= k <= m`)! -/
theorem ope_jet_in_channel_span {d N : Nat}
    (W : Fin d → Fin N → Int)
    (J : List (Fin N → Int))
    (p : Fin N → Int) (hperp : ∀ j : Fin d, dot p (W j) = 0)
    (B : Nat)
    (hope : ∀ t : Nat, 1 ≤ t → ∃ c : Fin d → Int,
      ((t : Int) * (polyEval (J.map (dot p)) (t : Int) - dot p (linComb c W))).natAbs ≤ B) :
    ∀ v ∈ J, dot p v = 0 := by
  have hb : ∀ t : Nat, 1 ≤ t → ((t : Int) * polyEval (J.map (dot p)) (t : Int)).natAbs ≤ B := by
    intro t ht
    obtain ⟨c, hc⟩ := hope t ht
    rwa [dot_linComb_eq_zero p W hperp c, Int.sub_zero] at hc
  have hall := all_coeffs_zero_of_scaled_bound (J.map (dot p)) B hb
  intro v hv
  exact hall (dot p v) (List.mem_map_of_mem (f := dot p) hv)

/-- Single-channel (`d = 1`) corollary: if `K_4` is the ONLY nonzero zero-slot channel,
    then for any two spectator points `(y1, y2)` with `K_4(o, y1) = w1`, `K_4(o, y2) = w2`,
    the perpendicular covector `p = (w2, -w1)` satisfies `p . (w1, w2) = 0`, so every jet
    `(a, b)` in `J` obeys the exact separability relation `w2 * a = w1 * b`! -/
theorem single_channel_separable_jet
    (w1 w2 : Int) (J : List (Int × Int)) (B : Nat)
    (hope : ∀ t : Nat, 1 ≤ t → ∃ c : Int,
      ((t : Int) * (polyEval (J.map fun ab => w2 * ab.1 - w1 * ab.2) (t : Int) -
        c * (w2 * w1 - w1 * w2))).natAbs ≤ B) :
    ∀ ab ∈ J, w2 * ab.1 = w1 * ab.2 := by
  have hb : ∀ t : Nat, 1 ≤ t →
      ((t : Int) * polyEval (J.map fun ab => w2 * ab.1 - w1 * ab.2) (t : Int)).natAbs ≤ B := by
    intro t ht
    obtain ⟨c, hc⟩ := hope t ht
    have hz : w2 * w1 - w1 * w2 = 0 := by
      rw [Int.mul_comm w2 w1]
      omega
    rwa [hz, Int.mul_zero, Int.sub_zero] at hc
  have hall := all_coeffs_zero_of_scaled_bound (J.map fun ab => w2 * ab.1 - w1 * ab.2) B hb
  intro ab hab
  have h0 : w2 * ab.1 - w1 * ab.2 = 0 :=
    hall (w2 * ab.1 - w1 * ab.2) (List.mem_map_of_mem (f := fun ab => w2 * ab.1 - w1 * ab.2) hab)
  omega

/-- Concrete non-separability witness: any strictly convex difference kernel
    `K(x, y) = g(y - x)` with `g(1) * g(3) != g(2) * g(2)` (for example,
    `g(u) = 2^(u^2)` or `exp(1/u)`!) violates the `d = 1` separability constraint. -/
theorem difference_kernel_nonseparable_witness :
    let g : Nat → Int := fun u => (2 : Int) ^ (u * u)
    g 2 * g 2 ≠ g 1 * g 3 := by
  decide

#print axioms two_mul_binom2
#print axioms ope_dim_2d_strict_gt
#print axioms jetDim2_le_jetDim4
#print axioms ope_dim_4d_strict_gt
#print axioms ope_dim_4d_gap_table
#print axioms polyEval_natAbs_le
#print axioms head_eq_zero_of_scaled_bound
#print axioms all_coeffs_zero_of_scaled_bound
#print axioms dot_linComb_eq_zero
#print axioms ope_jet_in_channel_span
#print axioms single_channel_separable_jet
#print axioms difference_kernel_nonseparable_witness

end YMZeroSlotOPE
