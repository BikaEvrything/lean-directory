import AmmMath.TickMath

/-!!
# Strict monotonicity of `sqrtPriceAtTick` (b-036).

The helper lemmas here show that `ratioAtAbsTick` is strictly decreasing in the absolute
tick over the whole valid range; the positive branch of `sqrtPriceAtTick` divides
`U128_MAX` by that ratio, so the sqrt price strictly increases with the tick.
-/

namespace B036

open AmmMath.TickMath

/-! ## The factor list -/

/-- The 19 factor pairs, bit 0 first: `(0, BIT0_FACTOR)` followed by `FACTORS`. -/
def F0 : List (Nat × Nat) := (0, BIT0_FACTOR) :: FACTORS

theorem F0_length : F0.length = 19 := by
  simp [F0, FACTORS]

/-- For `k < 19`, the `k`-th entry of `F0` is `(k, c_k)` with `c_k = (F0.getD k (0,0)).2`. -/
theorem F0_index (k : Nat) (hk : k < 19) : (F0.getD k (0, 0)).1 = k := by
  have h : (List.range 19).all (fun k => (F0.getD k (0, 0)).1 = k) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.2 hk))

theorem F0_factors_le (p : Nat × Nat) (hp : p ∈ F0) : p.2 ≤ Q64 := by
  have h : F0.all (fun p => p.2 ≤ Q64) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

/-- Splitting a list at `k`, keeping the head element: `l = l.take k ++ l.getD k default :: l.drop (k+1)`. -/
theorem split_get {α : Type} [Inhabited α] (l : List α) (k : Nat) (hk : k < l.length) :
    l = l.take k ++ l.getD k default :: l.drop (k + 1) := by
  have h1 : l.drop k = l.getD k default :: l.drop (k + 1) := by
    induction k generalizing l with
    | zero =>
      cases l with
      | nil => simp at hk
      | cons b rest => simp
    | succ k ih =>
      cases l with
      | nil => simp at hk
      | cons b rest => simpa using ih rest (by simpa using hk)
  calc
    l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    _ = l.take k ++ (l.getD k default :: l.drop (k + 1)) := by rw [h1]

theorem F0_split (k : Nat) (hk : k < 19) :
    F0 = F0.take k ++ (F0.getD k (0, 0)) :: F0.drop (k + 1) :=
  split_get F0 k (by rw [F0_length]; exact hk)

/-! ## `mulShift` -/

theorem q64_pos : 0 < Q64 := by
  unfold Q64
  decide

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ']; exact Nat.mul_pos (by decide) ih

theorem two_pow_pred_lt (k : Nat) : 2 ^ k - 1 < 2 ^ (k + 1) := by
  have h1 : 0 < 2 ^ k := two_pow_pos k
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem two_pow_lt_succ (k : Nat) : 2 ^ k < 2 ^ (k + 1) := by
  have h1 : 0 < 2 ^ k := two_pow_pos k
  rw [Nat.pow_succ', Nat.mul_comm]
  omega

theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r := by
  unfold mulShift
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left r hc)

theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c := by
  unfold mulShift
  exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)

/-- `mulShift` is superadditive in its first argument. -/
theorem mulShift_add (x y c : Nat) : mulShift (x + y) c ≥ mulShift x c + mulShift y c := by
  unfold mulShift
  rw [Nat.add_mul]
  have h1 : x * c / 2 ^ 64 * 2 ^ 64 ≤ x * c := Nat.div_mul_le_self _ _
  have h2 : y * c / 2 ^ 64 * 2 ^ 64 ≤ y * c := Nat.div_mul_le_self _ _
  change x * c / 2 ^ 64 + y * c / 2 ^ 64 ≤ (x * c + y * c) / 2 ^ 64
  rw [Nat.le_div_iff_mul_le (by exact q64_pos)]
  calc (x * c / 2 ^ 64 + y * c / 2 ^ 64) * 2 ^ 64
      = x * c / 2 ^ 64 * 2 ^ 64 + y * c / 2 ^ 64 * 2 ^ 64 := by rw [Nat.add_mul]
    _ ≤ x * c + y * c := Nat.add_le_add h1 h2

/-! ## `applyBits` -/

theorem applyBits_append (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih (if a.testBit i then mulShift r c else r)

theorem applyBits_congr (a b : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih _ hrest

theorem applyBits_all_true (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = true) :
    applyBits a l r = applyAll l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = true := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = true :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll, hi]
    exact ih (mulShift r c) hrest

theorem applyBits_all_false (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = false) :
    applyBits a l r = r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = false := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = false :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih r hrest

theorem applyBits_mono (a : Nat) (l : List (Nat × Nat)) {r r' : Nat} (h : r ≤ r') :
    applyBits a l r ≤ applyBits a l r' := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits]
    by_cases hv : a.testBit i
    · rw [if_pos hv, if_pos hv]
      exact ih (mulShift_mono _ _ _ h)
    · rw [if_neg hv, if_neg hv]
      exact ih h

/-- `applyBits` is superadditive in its seed. -/
theorem applyBits_add (a : Nat) (l : List (Nat × Nat)) (r d : Nat) :
    applyBits a l (r + d) ≥ applyBits a l r + applyBits a l d := by
  induction l generalizing r d with
  | nil => simp [applyBits]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits]
    by_cases hv : a.testBit i
    · rw [if_pos hv, if_pos hv, if_pos hv]
      exact Nat.le_trans (ih (mulShift r c) (mulShift d c))
        (applyBits_mono a rest (mulShift_add _ _ c))
    · rw [if_neg hv, if_neg hv, if_neg hv]
      exact ih r d

theorem applyAll_mono (l : List (Nat × Nat)) {r r' : Nat} (h : r ≤ r') :
    applyAll l r ≤ applyAll l r' := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p l' ih =>
    simp only [applyAll]
    exact ih (mulShift_mono _ _ _ h)

theorem applyAll_zero (l : List (Nat × Nat)) : applyAll l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p l' ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyAll]
    have h0 : mulShift 0 c = 0 := by unfold mulShift; simp
    rw [h0]
    exact ih

/-- Dropping entries from the fold can only increase the result. -/
theorem applyAll_filter_le (l : List (Nat × Nat)) (f : Nat × Nat → Bool) (r : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) : applyAll l r ≤ applyAll (l.filter f) r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p l' ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ l', q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, List.filter_cons]
    by_cases hv : f (i, c)
    · rw [if_pos hv]
      exact ih (mulShift r c) hrest
    · rw [if_neg hv]
      have h1 : applyAll l' (mulShift r c) ≤ applyAll l' r :=
        applyAll_mono l' (mulShift_le_self r c hc)
      exact Nat.le_trans h1 (ih r hrest)

/-- `applyBits a l r` is the fold over the bits of `a` that are set in `l`. -/
theorem applyBits_cons (a : Nat) (i : Nat) (c : Nat) (rest : List (Nat × Nat)) (r : Nat) :
    applyBits a ((i, c) :: rest) r =
      applyBits a rest (if a.testBit i then mulShift r c else r) := by
  simp only [applyBits]

theorem applyBits_eq_applyAll_filter (a : Nat) (l : List (Nat × Nat)) (r : Nat) :
    applyBits a l r = applyAll (l.filter (fun p => a.testBit p.1)) r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits, List.filter_cons, applyAll]
    by_cases hv : a.testBit i
    · rw [if_pos hv, if_pos hv]
      exact ih (mulShift r c)
    · rw [if_neg hv, if_neg hv]
      exact ih r

/-- The fold never exceeds its seed. -/
theorem applyAll_le_self (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) :
    applyAll l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll]
    refine Nat.le_trans (ih hrest (mulShift r c)) (mulShift_le_self r c hc)

/-! ## The numeric gap at every position -/

/-- For every `k < 19`, folding the factors above `k` into `rLo_k - c_k` is strictly positive,
where `rLo_k` is the fold of the factors below `k` starting from `Q64`. -/
theorem gap_pos_all :
    (List.range 19).all (fun k =>
      0 < applyAll (F0.drop (k + 1)) (applyAll (F0.take k) Q64 - (F0.getD k (0, 0)).2)) = true := by
  decide

theorem gap_pos (k : Nat) (hk : k < 19) :
    0 < applyAll (F0.drop (k + 1)) (applyAll (F0.take k) Q64 - (F0.getD k (0, 0)).2) :=
  of_decide_eq_true (List.all_eq_true.mp gap_pos_all k (List.mem_range.2 hk))

/-! ## `ratioAtAbsTick` as a fold over `F0` -/

theorem ratio_eq (a : Nat) : applyBits a F0 Q64 = ratioAtAbsTick a := by
  unfold F0 ratioAtAbsTick
  by_cases h : a.testBit 0
  · simp only [applyBits, if_pos h]
    have hmul : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := by
      unfold mulShift
      exact Nat.mul_div_cancel_left BIT0_FACTOR q64_pos
    rw [hmul]
  · simp only [applyBits, if_neg h]

/-! ## Bits of `q * 2^(k+1) + x` -/

theorem testBit_eq_mod2 (x i : Nat) :
    x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ i) % 2 with
  | zero => simp [h]
  | succ n =>
    have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
    have hn : n = 0 := by omega
    simp [h, hn]

/-- A multiple of `2^(k+1)` does not touch bits `≤ k`. -/
theorem testBit_add_mul_le (q k i x : Nat) (hx : x < 2 ^ (k + 1)) (hi : i ≤ k) :
    (q * 2 ^ (k + 1) + x).testBit i = x.testBit i := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have h1 : q * 2 ^ (k + 1) = 2 ^ i * (q * 2 ^ (k + 1 - i)) := by
    have hpow : 2 ^ (k + 1) = 2 ^ i * 2 ^ (k + 1 - i) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hquot : (q * 2 ^ (k + 1) + x) / 2 ^ i = q * 2 ^ (k + 1 - i) + x / 2 ^ i := by
    rw [h1, Nat.mul_add_div (two_pow_pos _)]
  have hq0 : (q * 2 ^ (k + 1 - i)) % 2 = 0 := by
    have hk : k + 1 - i = (k - i) + 1 := by omega
    rw [hk, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    exact Nat.mul_mod_right 2 (q * 2 ^ (k - i))
  have hpar : (q * 2 ^ (k + 1 - i) + x / 2 ^ i) % 2 = (x / 2 ^ i) % 2 := by
    rw [Nat.add_mod, hq0]
    simp
  rw [hquot, hpar]

/-- The bits of `2^k - 1` below `k`. -/
theorem testBit_pred_two_pow (k i : Nat) :
    (2 ^ k - 1).testBit i = if i < k then true else false := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ', Nat.mul_comm]
    have hsub : 2 * (2 ^ k - 1) + 1 = 2 * 2 ^ k - 1 := by
      have : 0 < 2 ^ k := two_pow_pos _
      omega
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [hpow]; exact hsub.symm
    rw [h]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [show i = (i - 1) + 1 by omega, Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv]
      rw [ih (i - 1)]
      simp

/-- The bits of `2^k`. -/
theorem testBit_two_pow (k i : Nat) :
    (2 ^ k).testBit i = if i = k then true else false := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => rw [Nat.testBit_succ]; simp
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ', Nat.mul_comm]
    rw [h]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [show i = (i - 1) + 1 by omega, Nat.testBit_succ]
      have hdiv : (2 * 2 ^ k) / 2 = 2 ^ k := by omega
      rw [hdiv]
      rw [ih (i - 1)]
      simp

/-- The bits of `q * 2^(k+1) + x` for `i ≥ k+1`: they are the bits of `q * 2^(k+1)`. -/
theorem testBit_add_mul_gt' (q k j x : Nat) (hx : x < 2 ^ (k + 1)) :
    (q * 2 ^ (k + 1) + x).testBit (j + (k + 1)) = (q * 2 ^ (k + 1)).testBit (j + (k + 1)) := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hz : 0 < 2 ^ (k + 1) := two_pow_pos _
  have hstep : (q * 2 ^ (k + 1) + x) / 2 ^ (k + 1) = q := by
    rw [Nat.mul_comm q (2 ^ (k + 1)), Nat.mul_add_div hz q x, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hj : j + (k + 1) = (k + 1) + j := by omega
  have hden : 2 ^ ((k + 1) + j) = 2 ^ (k + 1) * 2 ^ j := by rw [Nat.pow_add]
  have hquot : (q * 2 ^ (k + 1) + x) / 2 ^ (j + (k + 1)) = q / 2 ^ j := by
    rw [hj, hden, ← Nat.div_div_eq_div_mul, hstep]
  have hquot' : (q * 2 ^ (k + 1)) / 2 ^ (j + (k + 1)) = q / 2 ^ j := by
    rw [hj, hden, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.mul_div_right q hz]
  rw [hquot, hquot']

theorem testBit_add_mul_gt (q k i x : Nat) (hx : x < 2 ^ (k + 1)) (h : k < i) :
    (q * 2 ^ (k + 1) + x).testBit i = (q * 2 ^ (k + 1)).testBit i := by
  have hi : i = (i - (k + 1)) + (k + 1) := by omega
  rw [hi]
  exact testBit_add_mul_gt' q k (i - (k + 1)) x hx

/-- The carry when the low `k` bits of `a` are all set and bit `k` is clear: `a` has all of
`0..k-1` set, bit `k` clear, and bits above `k` as in `q * 2^(k+1)`. -/
theorem testBit_carry (q k i : Nat) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit i =
      if i < k then true
      else if i = k then false
      else (q * 2 ^ (k + 1)).testBit i := by
  by_cases h1 : i < k
  · rw [if_pos h1]
    rw [testBit_add_mul_le q k i (2 ^ k - 1) (two_pow_pred_lt _) (by omega)]
    rw [testBit_pred_two_pow k i, if_pos h1]
  · by_cases h2 : i = k
    · subst i
      have hlow : (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit k = false := by
        rw [testBit_add_mul_le q k k (2 ^ k - 1) (two_pow_pred_lt _) (Nat.le_refl k)]
        rw [testBit_pred_two_pow k k]
        simp
      simpa using hlow
    · rw [if_neg h1, if_neg h2]
      rw [show i = (i - (k + 1)) + (k + 1) by omega]
      exact testBit_add_mul_gt' q k (i - (k + 1)) (2 ^ k - 1) (two_pow_pred_lt _)

/-- The same for `a + 1`, whose low `k` bits are all clear and whose bit `k` is set. -/
theorem testBit_succ_carry (q k i : Nat) :
    (q * 2 ^ (k + 1) + 2 ^ k).testBit i =
      if i < k then false
      else if i = k then true
      else (q * 2 ^ (k + 1)).testBit i := by
  by_cases h1 : i < k
  · rw [if_pos h1]
    rw [testBit_add_mul_le q k i (2 ^ k) (two_pow_lt_succ _) (by omega)]
    rw [testBit_two_pow k i]
    have hne : i ≠ k := by omega
    simp [hne]
  · by_cases h2 : i = k
    · subst i
      have hlow : (q * 2 ^ (k + 1) + 2 ^ k).testBit k = true := by
        rw [testBit_add_mul_le q k k (2 ^ k) (two_pow_lt_succ _) (Nat.le_refl k)]
        rw [testBit_two_pow k k]
        simp
      simpa using hlow
    · rw [if_neg h1, if_neg h2]
      rw [show i = (i - (k + 1)) + (k + 1) by omega]
      exact testBit_add_mul_gt' q k (i - (k + 1)) (2 ^ k) (two_pow_lt_succ _)

/-! ## Writing `a` with a run of trailing ones -/

theorem pred_two_pow_lt (k : Nat) : 2 ^ k - 1 < 2 ^ (k + 1) := by
  have h1 : 2 ^ k - 1 < 2 ^ k := by
    have : 0 < 2 ^ k := two_pow_pos _
    omega
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Every `a` below `2^n - 1` is `q * 2^(k+1) + (2^k - 1)` for some `k < n`. -/
theorem exists_carry (n a : Nat) (ha : a < 2 ^ n - 1) :
    ∃ k < n, ∃ q, a = q * 2 ^ (k + 1) + (2 ^ k - 1) := by
  induction n generalizing a with
  | zero => simp at ha
  | succ n ih =>
    have ha' : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · refine ⟨0, Nat.zero_lt_succ n, a / 2, ?_⟩
      rw [ha', h]
      omega
    · have h1 : a / 2 < 2 ^ n - 1 := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ', Nat.mul_comm]
        rw [ha', h] at ha
        rw [hpow] at ha
        have hle : a / 2 ≤ 2 ^ n - 1 := by omega
        have hne : a / 2 ≠ 2 ^ n - 1 := by
          intro heq
          have ha2 : a = 2 * (2 ^ n - 1) + 1 := by omega
          rw [ha2] at ha
          omega
        omega
      obtain ⟨k, hk, q, hq⟩ := ih (a / 2) h1
      refine ⟨k + 1, Nat.succ_lt_succ hk, q, ?_⟩
      have hpow1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ', Nat.mul_comm]
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ', Nat.mul_comm]
      rw [ha', h, hq]
      have h1' : 2 * (q * 2 ^ (k + 1)) = q * 2 ^ (k + 2) := by
        rw [hpow1]
        simp [Nat.mul_comm, Nat.mul_left_comm]
      rw [Nat.mul_add, h1', Nat.add_assoc]
      have h2 : 2 * (2 ^ k - 1) + 1 = 2 * 2 ^ k - 1 := by
        have : 0 < 2 ^ k := two_pow_pos _
        omega
      rw [h2, hpow2]

/-! ## The core step: adding one to the tick strictly lowers the ratio -/

/-- Every entry of `F0.take k` has index below `k`. -/
theorem take_lt (k : Nat) (hk : k < 19) : ∀ p ∈ F0.take k, p.1 < k := by
  have h : (List.range 19).all (fun k => (F0.take k).all (fun p => p.1 < k)) = true := by decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.2 hk)) p hp)

/-- Every entry of `F0.drop (k+1)` has index above `k`. -/
theorem drop_gt (k : Nat) (hk : k < 19) : ∀ p ∈ F0.drop (k + 1), k < p.1 := by
  have h : (List.range 19).all (fun k => (F0.drop (k + 1)).all (fun p => k < p.1)) = true := by decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.2 hk)) p hp)

/-- `a + 1` from the carry decomposition: the low run of ones becomes a single one at `k`. -/
theorem carry_succ (q k : Nat) (a : Nat) (hq : a = q * 2 ^ (k + 1) + (2 ^ k - 1)) :
    a + 1 = q * 2 ^ (k + 1) + 2 ^ k := by
  rw [hq]
  have h : 2 ^ k - 1 + 1 = 2 ^ k := by
    have := two_pow_pos k
    omega
  omega

/-- If `a` has a run of `k` trailing ones and a clear bit `k`, then `ratioAtAbsTick` strictly drops at `a + 1`. -/
theorem ratio_succ_lt (a : Nat) (ha : a < 2 ^ 19 - 1) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk, q, hq⟩ := exists_carry 19 a ha
  have hk19 : k < 19 := hk
  let c := (F0.getD k (0, 0)).2
  let rest := F0.drop (k + 1)
  have hpair : F0.getD k (0, 0) = (k, c) := by
    apply Prod.ext
    · rw [F0_index k hk19]
    · rfl
  have hsplit : F0 = F0.take k ++ (k, c) :: rest := by
    have h := F0_split k hk19
    rw [hpair] at h
    simpa [rest] using h
  have hsucc : a + 1 = q * 2 ^ (k + 1) + 2 ^ k := carry_succ q k a hq
  have ha_pre : ∀ p ∈ F0.take k, a.testBit p.1 = true := by
    intro p hp
    rw [hq, testBit_carry q k p.1, if_pos (take_lt k hk19 p hp)]
  have hs_pre : ∀ p ∈ F0.take k, (a + 1).testBit p.1 = false := by
    intro p hp
    rw [hsucc, testBit_succ_carry q k p.1, if_pos (take_lt k hk19 p hp)]
  have ha_mid : a.testBit k = false := by
    rw [hq, testBit_carry q k k]
    simp
  have hs_mid : (a + 1).testBit k = true := by
    rw [hsucc, testBit_succ_carry q k k]
    simp
  have hrest : ∀ p ∈ rest, a.testBit p.1 = (a + 1).testBit p.1 := by
    intro p hp
    rw [hsucc, hq, testBit_carry q k p.1, testBit_succ_carry q k p.1]
    have hg : k < p.1 := drop_gt k hk19 p hp
    have h1 : ¬ p.1 < k := by omega
    have h2 : p.1 ≠ k := by omega
    simp [h1, h2]
  rw [← ratio_eq, ← ratio_eq, hsplit, applyBits_append, applyBits_append]
  rw [applyBits_all_true a _ _ ha_pre, applyBits_all_false (a + 1) _ _ hs_pre]
  rw [applyBits_cons, applyBits_cons]
  rw [if_pos hs_mid, if_neg (by rw [ha_mid]; simp)]
  have hmul : mulShift Q64 c = c := by
    unfold mulShift
    exact Nat.mul_div_cancel_left c q64_pos
  rw [hmul]
  rw [applyBits_congr a (a + 1) rest _ hrest]
  let rLo := applyAll (F0.take k) Q64
  have hgap : 0 < applyAll rest (rLo - c) := by
    simpa [rLo, rest, c] using gap_pos k hk19
  have hc_le : c ≤ rLo := by
    by_cases h : c ≤ rLo
    · exact h
    · exfalso
      have : rLo - c = 0 := by omega
      rw [this, applyAll_zero] at hgap
      exact (Nat.lt_irrefl 0) hgap
  have hfilter : applyBits (a + 1) rest (rLo - c) ≥ applyAll rest (rLo - c) := by
    rw [applyBits_eq_applyAll_filter]
    exact applyAll_filter_le rest (fun p => (a + 1).testBit p.1) (rLo - c)
      (fun p hp => F0_factors_le p (List.mem_of_mem_drop hp))
  have hpos : 0 < applyBits (a + 1) rest (rLo - c) := Nat.lt_of_lt_of_le hgap hfilter
  have hsum : applyBits (a + 1) rest c + applyBits (a + 1) rest (rLo - c) ≤
      applyBits (a + 1) rest rLo := by
    calc applyBits (a + 1) rest c + applyBits (a + 1) rest (rLo - c)
        ≤ applyBits (a + 1) rest (c + (rLo - c)) := applyBits_add (a + 1) rest c (rLo - c)
      _ = applyBits (a + 1) rest rLo := by rw [Nat.add_sub_of_le hc_le]
  have h2 : applyBits (a + 1) rest c <
      applyBits (a + 1) rest c + applyBits (a + 1) rest (rLo - c) := by omega
  exact Nat.lt_of_lt_of_le h2 hsum

/-! ## Monotonicity of the ratio on naturals -/

theorem ratio_zero : ratioAtAbsTick 0 = Q64 := by
  decide

theorem ratio_mono_nat (a b : Nat) (ha : a < 2 ^ 19 - 1) (hb : b < 2 ^ 19 - 1)
    (hab : a ≤ b) : ratioAtAbsTick b ≤ ratioAtAbsTick a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have hb' : b < 2 ^ 19 - 1 := by omega
      exact Nat.le_trans (Nat.le_of_lt (ratio_succ_lt b hb')) (ih hb' h)
    · have : a = b + 1 := by omega
      subst a
      exact Nat.le_refl _

theorem ratio_mono_nat_lt (a b : Nat) (ha : a < 2 ^ 19 - 1) (hb : b < 2 ^ 19 - 1)
    (hab : a < b) : ratioAtAbsTick b < ratioAtAbsTick a := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · have hb' : b < 2 ^ 19 - 1 := by omega
      by_cases hab' : a < b
      · exact Nat.lt_trans (ratio_succ_lt b hb') (ih hb' hab')
      · have : a = b := by omega
        subst a
        exact ratio_succ_lt b hb'
    · have : a = b + 1 := by omega
      exfalso
      omega

theorem ratio_le_Q64 (a : Nat) (ha : a < 2 ^ 19 - 1) : ratioAtAbsTick a ≤ Q64 := by
  have h := ratio_mono_nat 0 a (by omega) ha (Nat.zero_le a)
  simpa [ratio_zero] using h

theorem ratio_lt_Q64 (a : Nat) (ha0 : 0 < a) (ha : a < 2 ^ 19 - 1) :
    ratioAtAbsTick a < Q64 := by
  have h := ratio_mono_nat_lt 0 a (by omega) ha ha0
  simpa [ratio_zero] using h

theorem ratio_pos (a : Nat) (ha : a < 2 ^ 19 - 1) : 0 < ratioAtAbsTick a := by
  have h := ratio_mono_nat a (2 ^ 19 - 2) (by omega) (by omega) (by omega)
  have hmin : 0 < ratioAtAbsTick (2 ^ 19 - 2) := by decide
  exact Nat.lt_of_lt_of_le hmin h

/-! ## Natural absolute value and the tick range -/

theorem natAbs_of_nonneg (t : Int) (h : 0 ≤ t) : t.natAbs = t.toNat := by
  have h1 : (t.natAbs : Int) = t := Int.natAbs_of_nonneg h
  have h2 : (t.toNat : Int) = t := Int.toNat_of_nonneg h
  omega

theorem natAbs_lt_of_nonneg (t t' : Int) (ht : 0 ≤ t) (hlt : t < t') :
    t.natAbs < t'.natAbs := by
  rw [natAbs_of_nonneg t ht, natAbs_of_nonneg t' (by omega)]
  exact (Int.toNat_lt_toNat (m := t') (by omega : 0 < t')).mpr hlt

theorem natAbs_eq_neg_toNat (t : Int) (h : t ≤ 0) : t.natAbs = (-t).toNat := by
  have h1 : (-t).natAbs = t.natAbs := Int.natAbs_neg t
  have h2 : (-t).natAbs = (-t).toNat := natAbs_of_nonneg (-t) (by omega)
  omega

theorem natAbs_gt_of_neg (t t' : Int) (hlt : t < t') (ht' : t' ≤ 0) :
    t'.natAbs < t.natAbs := by
  rw [natAbs_eq_neg_toNat t' ht', natAbs_eq_neg_toNat t (by omega)]
  exact (Int.toNat_lt_toNat (m := -t) (by omega : 0 < -t)).mpr (by omega)

theorem tick_range (u : Int) (h1 : MIN_TICK ≤ u) (h2 : u ≤ MAX_TICK) :
    u.natAbs < 2 ^ 19 - 1 := by
  have h1' : -443636 ≤ u := by simpa [MIN_TICK] using h1
  have h2' : u ≤ 443636 := by simpa [MAX_TICK] using h2
  have hle : u.natAbs ≤ 443636 := by
    rcases Int.natAbs_eq u with h | h
    · omega
    · omega
  omega

/-! ## Division -/

/-- If `r < r'` and `r * r' ≤ a` then `a / r' < a / r` (for positive `r`). -/
theorem div_lt_div_of_lt (a r r' : Nat) (hr1 : 1 ≤ r) (hr : r < r') (h2 : r * r' ≤ a) :
    a / r' < a / r := by
  have hrp : 0 < r' := by omega
  rw [Nat.div_lt_iff_lt_mul (k := r') (x := a) (y := a / r) hrp]
  have hr1' : 0 < r := by omega
  have h1 : r * (r + 1) ≤ a := Nat.le_trans (Nat.mul_le_mul_left r (by omega : r + 1 ≤ r')) h2
  have hqr : r + 1 ≤ a / r := by
    rw [Nat.le_div_iff_mul_le hr1']
    calc (r + 1) * r = r * (r + 1) := Nat.mul_comm _ _
      _ ≤ a := h1
  have hmod : a % r < r := Nat.mod_lt a hr1'
  have hlt_ar : a % r < a / r := Nat.lt_of_lt_of_le hmod (by omega : r ≤ a / r)
  have hgt : a < (a / r) * (r + 1) := by
    calc a = r * (a / r) + a % r := (Nat.div_add_mod a r).symm
      _ < r * (a / r) + a / r := Nat.add_lt_add_left hlt_ar (r * (a / r))
      _ = (a / r) * (r + 1) := by
        rw [Nat.mul_add, Nat.mul_comm r (a / r)]
        simp
  have hrr' : r + 1 ≤ r' := by omega
  calc a < (a / r) * (r + 1) := hgt
    _ ≤ (a / r) * r' := Nat.mul_le_mul_left _ hrr'

end B036

open B036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hrt (u : Int) (h1 : MIN_TICK ≤ u) (h2 : u ≤ MAX_TICK) : u.natAbs < 2 ^ 19 - 1 :=
    tick_range u h1 h2
  by_cases ht : 0 < t
  · have ht' : 0 < t' := by omega
    rw [sqrtPriceAtTick, if_pos ht, sqrtPriceAtTick, if_pos ht']
    have hnat : t.natAbs < t'.natAbs := natAbs_lt_of_nonneg t t' (by omega) hlt
    have hratio : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
      ratio_mono_nat_lt t.natAbs t'.natAbs (hrt t hlo (by omega)) (hrt t' (by omega) hhi) hnat
    have hpos : 0 < ratioAtAbsTick t'.natAbs := ratio_pos t'.natAbs (hrt t' (by omega) hhi)
    have hr1 : 1 ≤ ratioAtAbsTick t'.natAbs := by omega
    have hltQ : ratioAtAbsTick t'.natAbs < Q64 :=
      ratio_lt_Q64 t'.natAbs (by omega) (hrt t' (by omega) hhi)
    have hltQ' : ratioAtAbsTick t.natAbs < Q64 :=
      ratio_lt_Q64 t.natAbs (by omega) (hrt t hlo (by omega))
    have h2 : ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs ≤ U128_MAX := by
      have h1' : ratioAtAbsTick t'.natAbs ≤ Q64 - 1 := Nat.le_sub_one_of_lt hltQ
      have h2' : ratioAtAbsTick t.natAbs ≤ Q64 - 1 := Nat.le_sub_one_of_lt hltQ'
      have hmul : ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs ≤ (Q64 - 1) * (Q64 - 1) :=
        Nat.mul_le_mul h1' h2'
      have hprod : (Q64 - 1) * (Q64 - 1) < U128_MAX := by
        unfold Q64 U128_MAX
        omega
      omega
    exact div_lt_div_of_lt U128_MAX (ratioAtAbsTick t'.natAbs) (ratioAtAbsTick t.natAbs) hr1 hratio h2
  · have ht0 : t ≤ 0 := by omega
    by_cases ht' : 0 < t'
    · rw [sqrtPriceAtTick, if_neg ht, sqrtPriceAtTick, if_pos ht']
      have hnatpos : 0 < t'.natAbs := Int.natAbs_pos.mpr (by omega)
      have hratio_lt : ratioAtAbsTick t'.natAbs < Q64 :=
        ratio_lt_Q64 t'.natAbs hnatpos (hrt t' (by omega) hhi)
      have hratio_le : ratioAtAbsTick t.natAbs ≤ Q64 :=
        ratio_le_Q64 t.natAbs (hrt t hlo (by omega))
      have hpos : 0 < ratioAtAbsTick t'.natAbs := ratio_pos t'.natAbs (hrt t' (by omega) hhi)
      have hq : Q64 < U128_MAX / ratioAtAbsTick t'.natAbs := by
        rw [Nat.lt_div_iff_mul_lt (k := ratioAtAbsTick t'.natAbs) hpos]
        have h1 : ratioAtAbsTick t'.natAbs ≤ Q64 - 1 := Nat.le_sub_one_of_lt hratio_lt
        have hprod : Q64 * ratioAtAbsTick t'.natAbs + (ratioAtAbsTick t'.natAbs - 1) < U128_MAX := by
          calc Q64 * ratioAtAbsTick t'.natAbs + (ratioAtAbsTick t'.natAbs - 1)
              ≤ Q64 * (Q64 - 1) + ((Q64 - 1) - 1) := by
                apply Nat.add_le_add
                · exact Nat.mul_le_mul_left _ h1
                · omega
          _ < U128_MAX := by unfold Q64 U128_MAX; omega
        omega
      omega
    · have ht'0 : t' ≤ 0 := by omega
      rw [sqrtPriceAtTick, if_neg ht, sqrtPriceAtTick, if_neg ht']
      have hnat : t'.natAbs < t.natAbs := natAbs_gt_of_neg t t' hlt ht'0
      exact ratio_mono_nat_lt t'.natAbs t.natAbs (hrt t' (by omega) hhi) (hrt t (by omega) (by omega)) hnat