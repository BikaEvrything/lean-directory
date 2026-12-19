import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hstx_regs : (step (.stx w dst off src) s).regs = s.regs := by
    unfold step
    simp only [RegFile.get] at writable
    simp only [RegFile.get]
    simp [writable]
  have hstx_mem : (step (.stx w dst off src) s).mem =
      writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
        (s.regs.get src % 2 ^ (w.bytes * 8)) w := by
    unfold step
    simp only [RegFile.get] at writable
    simp only [RegFile.get]
    simp [writable]
  have hstx_regions : (step (.stx w dst off src) s).regions = s.regions := by
    rw [step_preserves_regions]
  have hA : effectiveAddr ((step (.stx w dst off src) s).regs.get src') off' =
      effectiveAddr (s.regs.get dst) off := by
    rw [hstx_regs]
    exact sameAddr
  have any_of_any : ∀ (p q : Region → Bool), (∀ r, p r = true → q r = true) →
      ∀ l : List Region, l.any p = true → l.any q = true := by
    intro p q hpq l
    induction l with
    | nil => intro h; simp at h
    | cons r rs ih =>
      intro h
      simp only [List.any_cons, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (hpq r h)
      · exact Or.inr (ih h)
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold SVM.SBPF.Memory.RegionTable.containsRange
    unfold SVM.SBPF.Memory.RegionTable.containsWritable at writable
    unfold SVM.SBPF.Memory.Region.isData SVM.SBPF.Memory.Region.contains at writable ⊢
    exact any_of_any
      (fun r => r.textSlots.isEmpty && r.writable &&
        decide (r.start ≤ effectiveAddr (s.regs.get dst) off ∧
          effectiveAddr (s.regs.get dst) off + w.bytes ≤ r.start + r.size))
      (fun r => r.textSlots.isEmpty &&
        decide (r.start ≤ effectiveAddr (s.regs.get dst) off ∧
          effectiveAddr (s.regs.get dst) off + w.bytes ≤ r.start + r.size))
      (fun r hr => by
        simp only [Bool.and_eq_true] at hr
        rcases hr with ⟨hr1, hr2⟩
        rcases hr1 with ⟨hw, hc⟩
        simp only [Bool.and_eq_true]
        exact ⟨hw, hr2⟩)
      s.regions.regions writable
  have hread : ∀ (mem : Mem) (addr v : Nat), v < 2 ^ (w.bytes * 8) →
      readByWidth (writeByWidth mem addr v w) addr w = v := by
    intro mem addr v hv
    cases w
    · simp only [readByWidth, writeByWidth, Width.bytes] at hv ⊢
      change (Mem.read (writeU8 mem addr v) addr) % 256 = v
      rw [writeU8_read_at]
      omega
    · simp only [readByWidth, writeByWidth, Width.bytes] at hv ⊢
      change (Mem.read (writeU16 mem addr v) addr) % 256 +
        (Mem.read (writeU16 mem addr v) (addr + 1)) % 256 * 0x100 = v
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    · simp only [readByWidth, writeByWidth, Width.bytes] at hv ⊢
      change (Mem.read (writeU32 mem addr v) addr) % 256 +
        (Mem.read (writeU32 mem addr v) (addr + 1)) % 256 * 0x100 +
        (Mem.read (writeU32 mem addr v) (addr + 2)) % 256 * 0x10000 +
        (Mem.read (writeU32 mem addr v) (addr + 3)) % 256 * 0x1000000 = v
      rw [writeU32_read_at_0, writeU32_read_at_1, writeU32_read_at_2, writeU32_read_at_3]
      omega
    · simp only [readByWidth, writeByWidth, Width.bytes] at hv ⊢
      change (Mem.read (writeU64 mem addr v) addr) % 256 +
        (Mem.read (writeU64 mem addr v) (addr + 1)) % 256 * 0x100 +
        (Mem.read (writeU64 mem addr v) (addr + 2)) % 256 * 0x10000 +
        (Mem.read (writeU64 mem addr v) (addr + 3)) % 256 * 0x1000000 +
        (Mem.read (writeU64 mem addr v) (addr + 4)) % 256 * 0x100000000 +
        (Mem.read (writeU64 mem addr v) (addr + 5)) % 256 * 0x10000000000 +
        (Mem.read (writeU64 mem addr v) (addr + 6)) % 256 * 0x1000000000000 +
        (Mem.read (writeU64 mem addr v) (addr + 7)) % 256 * 0x100000000000000 = v
      rw [writeU64_read_at_0, writeU64_read_at_1, writeU64_read_at_2, writeU64_read_at_3,
          writeU64_read_at_4, writeU64_read_at_5, writeU64_read_at_6, writeU64_read_at_7]
      omega
  have hldx_step : ∀ (s2 : State) (a : Nat),
      a = effectiveAddr (s2.regs.get src') off' →
      s2.regions.containsRange a w.bytes = true →
      (step (.ldx w dst' src' off') s2).regs.get dst' =
        readByWidth s2.mem a w := by
    intro s2 a ha h
    rw [ha] at h ⊢
    cases dst' <;> simp only [RegFile.get] at h ⊢ <;> simp [step, h] <;>
      (try (exfalso; exact notFp rfl))
  have hldx : (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      readByWidth (step (.stx w dst off src) s).mem
        (effectiveAddr ((step (.stx w dst off src) s).regs.get src') off') w :=
    hldx_step (step (.stx w dst off src) s)
      (effectiveAddr ((step (.stx w dst off src) s).regs.get src') off') rfl
      (by rw [hstx_regions, hA, hrange])
  rw [hldx, hstx_mem, hA]
  have hv : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) :=
    Nat.mod_lt _ (Nat.pow_pos (a := 2) (n := w.bytes * 8) (by decide))
  exact hread s.mem (effectiveAddr (s.regs.get dst) off) (s.regs.get src % 2 ^ (w.bytes * 8)) hv