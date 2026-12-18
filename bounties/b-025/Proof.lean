import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h0 : p.shares = 0
  · unfold addLiq
    simp only [h0, ite_true]
    have hr : p.r0 = 0 ∧ p.r1 = 0 := hempty h0
    simp only [hr.1, hr.2, Nat.zero_add]
    let s := (a0 * a1).sqrt
    change (removeLiq {r0 := a0, r1 := a1, shares := s, feeBps := p.feeBps} s).2.1 ≤ a0 ∧
           (removeLiq {r0 := a0, r1 := a1, shares := s, feeBps := p.feeBps} s).2.2 ≤ a1
    rcases Nat.eq_zero_or_pos s with hs0 | hsPos
    · have h1 : (removeLiq {r0 := a0, r1 := a1, shares := s, feeBps := p.feeBps} s).2.1 = 0 := by
        simp [removeLiq, hs0]
      have h2 : (removeLiq {r0 := a0, r1 := a1, shares := s, feeBps := p.feeBps} s).2.2 = 0 := by
        simp [removeLiq, hs0]
      constructor
      · rw [h1]; omega
      · rw [h2]; omega
    · have h0' : s * a0 / s = a0 := Nat.mul_div_cancel_left a0 hsPos
      have h1' : s * a1 / s = a1 := Nat.mul_div_cancel_left a1 hsPos
      have h1 : (removeLiq {r0 := a0, r1 := a1, shares := s, feeBps := p.feeBps} s).2.1 = a0 := by
        dsimp [removeLiq]
        rw [Nat.min_self, h0']
      have h2 : (removeLiq {r0 := a0, r1 := a1, shares := s, feeBps := p.feeBps} s).2.2 = a1 := by
        dsimp [removeLiq]
        rw [Nat.min_self, h1']
      constructor
      · rw [h1]; exact Nat.le_refl a0
      · rw [h2]; exact Nat.le_refl a1
  · unfold addLiq
    simp only [h0, ite_false]
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    change (removeLiq {r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m, feeBps := p.feeBps} m).2.1 ≤ a0 ∧
           (removeLiq {r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m, feeBps := p.feeBps} m).2.2 ≤ a1
    have hm_eq : m = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := rfl
    have hmin0 : m ≤ a0 * p.shares / p.r0 := by rw [hm_eq]; exact Nat.min_le_left _ _
    have hmin1 : m ≤ a1 * p.shares / p.r1 := by rw [hm_eq]; exact Nat.min_le_right _ _
    have hS : 0 < p.shares := Nat.pos_of_ne_zero h0
    have hSm : 0 < p.shares + m := Nat.add_pos_left hS m
    have hmul0 : m * p.r0 ≤ a0 * p.shares := by
      calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 := Nat.mul_le_mul_right p.r0 hmin0
        _ ≤ a0 * p.shares := Nat.div_mul_le_self (a0 * p.shares) p.r0
    have hmul1 : m * p.r1 ≤ a1 * p.shares := by
      calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 := Nat.mul_le_mul_right p.r1 hmin1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self (a1 * p.shares) p.r1
    have h0' : m * (p.r0 + a0) ≤ a0 * (p.shares + m) := by
      calc m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
        _ ≤ a0 * p.shares + m * a0 := Nat.add_le_add_right hmul0 _
        _ = a0 * p.shares + a0 * m := by rw [Nat.mul_comm m a0]
        _ = a0 * (p.shares + m) := by rw [Nat.mul_add]
    have h1' : m * (p.r1 + a1) ≤ a1 * (p.shares + m) := by
      calc m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
        _ ≤ a1 * p.shares + m * a1 := Nat.add_le_add_right hmul1 _
        _ = a1 * p.shares + a1 * m := by rw [Nat.mul_comm m a1]
        _ = a1 * (p.shares + m) := by rw [Nat.mul_add]
    have h0'' : (removeLiq {r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m, feeBps := p.feeBps} m).2.1 ≤ a0 := by
      dsimp [removeLiq]
      rw [Nat.min_eq_left (Nat.le_add_left _ _)]
      rw [Nat.mul_comm a0 (p.shares + m)] at h0'
      exact Nat.div_le_of_le_mul h0'
    have h1'' : (removeLiq {r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m, feeBps := p.feeBps} m).2.2 ≤ a1 := by
      dsimp [removeLiq]
      rw [Nat.min_eq_left (Nat.le_add_left _ _)]
      rw [Nat.mul_comm a1 (p.shares + m)] at h1'
      exact Nat.div_le_of_le_mul h1'
    constructor
    · simpa [m] using h0''
    · simpa [m] using h1''

