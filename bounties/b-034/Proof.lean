import LeanGuard

open LeanGuard

/-! Canonical encodings and the decompositions the decoder gives. -/

theorem takeN_eq {w : Nat} {r k r' : Bytes} (h : takeN w r = some (k, r')) :
    r = k ++ r' ∧ k.length = w := by
  by_cases hw : w ≤ r.length
  · have h' : takeN w r = some (r.take w, r.drop w) := by simp [takeN, hw]
    rw [h'] at h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(List.take_append_drop w r).symm, by simp [hw]⟩
  · have h' : takeN w r = none := by simp [takeN, hw]
    rw [h'] at h
    cases h

theorem encCompact_eq_lt (n : Nat) (h : n < 0x80) :
    encCompact n = [UInt8.ofNat n] := by
  rw [encCompact, if_pos h]

/-- The two-byte compact encoding, with the bytes spelled out. -/
theorem encCompact_eq_bytes2 (b0 b1 : UInt8) (hb0 : 0x80 ≤ b0.toNat) (hb0u : b0.toNat < 0x100)
    (hb1pos : 0 < b1.toNat) (hb1n : b1.toNat < 0x80) :
    encCompact (b0.toNat - 0x80 + 128 * b1.toNat) = [b0, b1] := by
  have hb0lt : b0.toNat - 0x80 < 0x80 := by omega
  have hback : (b0.toNat - 0x80) + 0x80 = b0.toNat := by omega
  have hmod : (b0.toNat - 0x80 + 128 * b1.toNat) % 0x80 = b0.toNat - 0x80 := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hb0lt
  have hdiv : (b0.toNat - 0x80 + 128 * b1.toNat) / 0x80 = b1.toNat := by
    rw [show (b0.toNat - 0x80 + 128 * b1.toNat) / 0x80 =
        (b0.toNat - 0x80) / 0x80 + b1.toNat from
      Nat.add_mul_div_left (b0.toNat - 0x80) b1.toNat (by decide : 0 < 0x80)]
    rw [Nat.div_eq_of_lt hb0lt, Nat.zero_add]
  rw [encCompact, if_neg (by omega), if_pos (by omega), hmod, hdiv, hback]
  simp [UInt8.ofNat_toNat]

/-- The three-byte compact encoding, with the bytes spelled out. -/
theorem encCompact_eq_bytes3 (b0 b1 b2 : UInt8) (hb0 : 0x80 ≤ b0.toNat) (hb0u : b0.toNat < 0x100)
    (hb1 : 0x80 ≤ b1.toNat) (hb1u : b1.toNat < 0x100)
    (hb2pos : 0 < b2.toNat) (hb2le : b2.toNat ≤ 3) :
    encCompact (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) = [b0, b1, b2] := by
  have hb0lt : b0.toNat - 0x80 < 0x80 := by omega
  have hb1lt : b1.toNat - 0x80 < 0x80 := by omega
  have hinner_lt : b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) < 0x4000 := by omega
  have hsplit : b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat =
      (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) + 0x80 * (0x80 * b2.toNat) := by omega
  have hback0 : (b0.toNat - 0x80) + 0x80 = b0.toNat := by omega
  have hback1 : (b1.toNat - 0x80) + 0x80 = b1.toNat := by omega
  have hmod0 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) % 0x80 = b0.toNat - 0x80 := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hb0lt
  have hdiv0 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) / 0x80 = b1.toNat - 0x80 := by
    rw [show (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) / 0x80 =
        (b0.toNat - 0x80) / 0x80 + (b1.toNat - 0x80) from
      Nat.add_mul_div_left (b0.toNat - 0x80) (b1.toNat - 0x80) (by decide : 0 < 0x80)]
    rw [Nat.div_eq_of_lt hb0lt, Nat.zero_add]
  have hmod : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 0x80 = b0.toNat - 0x80 := by
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact hmod0
  have hdiv : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 0x80 =
      (b1.toNat - 0x80) + 0x80 * b2.toNat := by
    rw [hsplit]
    rw [show (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 0x80 * (0x80 * b2.toNat)) / 0x80 =
        (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) / 0x80 + (0x80 * b2.toNat) from
      Nat.add_mul_div_left _ _ (by decide : 0 < 0x80)]
    rw [hdiv0]
  have hmod1 : (b1.toNat - 0x80 + 128 * b2.toNat) % 0x80 = b1.toNat - 0x80 := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hb1lt
  have hdiv2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 0x4000 = b2.toNat := by
    rw [show (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 0x4000 =
        (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) / 0x4000 + b2.toNat from
      Nat.add_mul_div_left _ _ (by decide : 0 < 0x4000)]
    rw [Nat.div_eq_of_lt hinner_lt, Nat.zero_add]
  rw [encCompact, if_neg (by omega), if_neg (by omega), hmod, hdiv, hdiv2, hmod1, hback0, hback1]
  simp [UInt8.ofNat_toNat]

theorem decCompact_eq (b : Bytes) {n : Nat} {r : Bytes} (h : decCompact b = some (n, r)) :
    b = encCompact n ++ r := by
  cases b with
  | nil =>
    simp [decCompact] at h
  | cons b0 r0 =>
    cases r0 with
    | nil =>
      by_cases hb : b0 < 0x80
      · simp [decCompact, hb] at h
        obtain ⟨hn, hr⟩ := h
        rw [← hn, hr]
        rw [encCompact_eq_lt (b0.toNat) (by exact hb)]
        simp [UInt8.ofNat_toNat]
      · exfalso
        simp [decCompact, hb] at h
    | cons b1 r1 =>
      by_cases hb0 : b0 < 0x80
      · simp [decCompact, hb0] at h
        obtain ⟨hn, hr⟩ := h
        rw [← hn, hr]
        rw [encCompact_eq_lt (b0.toNat) (by exact hb0)]
        simp [UInt8.ofNat_toNat]
      · have hb0' : ¬ b0.toNat < 0x80 := by exact hb0
        have hb0n : 0x80 ≤ b0.toNat := by omega
        have hb0u : b0.toNat < 0x100 := UInt8.toNat_lt b0
        by_cases hb1 : b1 < 0x80
        · have hb1' : b1.toNat < 0x80 := by exact hb1
          by_cases hb10 : b1 = 0
          · exfalso
            simp [decCompact, hb0, hb10] at h
          · have hb1pos : 0 < b1.toNat := by
              apply Nat.pos_of_ne_zero
              intro hz
              exact hb10 (UInt8.toNat_inj.mp (by simpa using hz))
            simp [decCompact, hb0, hb1, hb10] at h
            obtain ⟨hn, hr⟩ := h
            rw [← hn, hr]
            rw [encCompact_eq_bytes2 b0 b1 hb0n hb0u hb1pos hb1']
            simp
        · have hb1' : ¬ b1.toNat < 0x80 := by exact hb1
          have hb1n : 0x80 ≤ b1.toNat := by omega
          have hb1u : b1.toNat < 0x100 := UInt8.toNat_lt b1
          cases r1 with
          | nil =>
            exfalso
            simp [decCompact, hb0, hb1] at h
          | cons b2 r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · exfalso
              simp [decCompact, hb0, hb1, hb2] at h
            · have hb2ne : b2.toNat ≠ 0 := by
                intro hz
                exact hb2 (Or.inl (UInt8.toNat_inj.mp (by simpa using hz)))
              have hb2le : b2.toNat ≤ 3 := by
                apply Nat.le_of_not_gt
                intro hz
                exact hb2 (Or.inr (by exact hz))
              have hb2pos : 0 < b2.toNat := Nat.pos_of_ne_zero hb2ne
              simp [decCompact, hb0, hb1, hb2] at h
              obtain ⟨hn, hr⟩ := h
              rw [← hn, hr]
              rw [encCompact_eq_bytes3 b0 b1 b2 hb0n hb0u hb1n hb1u hb2pos hb2le]
              simp

/-- Mapping `UInt8.toNat` and back is the identity. -/
theorem map_toNat_map_ofNat (as : List UInt8) : (as.map UInt8.toNat).map UInt8.ofNat = as := by
  induction as with
  | nil => rfl
  | cons b bs ih => simp [ih, UInt8.ofNat_toNat]

/-- A little-endian read of `w` bytes: the bytes read, the length and the value. -/
theorem readLE_eq {w : Nat} {r : Bytes} {n : Nat} {r' : Bytes}
    (h : readLE w r = some (n, r')) :
    ∃ k, k.length = w ∧ r = k ++ r' ∧ n = decLE k := by
  simp only [readLE] at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r''⟩, hk, hpair⟩ := h
  obtain ⟨rfl, rfl⟩ := hpair
  exact ⟨k, (takeN_eq hk).2, (takeN_eq hk).1, rfl⟩

/-- Reading one byte gives back that byte as the little-endian encoding of the value. -/
theorem readLE1_eq {r : Bytes} {n : Nat} {r' : Bytes} (h : readLE 1 r = some (n, r')) :
    r = encLE 1 n ++ r' := by
  obtain ⟨k, hklen, hk, hn⟩ := readLE_eq h
  cases k with
  | nil => simp at hklen
  | cons a r'' =>
    cases r'' with
    | nil =>
      have hn' : n = a.toNat := by simpa [decLE] using hn
      have hkenc : a :: [] = encLE 1 n := by
        simp [encLE, hn', UInt8.ofNat_toNat]
      rw [hk, hkenc]
    | cons b r''' => simp at hklen

/-- The canonical encoding of one compiled instruction, as `readIx` lays it out. -/
def encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ (ix.accts.map UInt8.ofNat) ++
    encCompact ix.data.length ++ ix.data

/-- Decoding an instruction recovers exactly its canonical encoding followed by the tail. -/
theorem readIx_eq {r : Bytes} {ix : CIx} {r' : Bytes} (h : readIx r = some (ix, r')) :
    r = encIx ix ++ r' := by
  simp only [readIx] at h
  obtain ⟨p0, hp0, hf0⟩ := (Option.bind_eq_some_iff.mp h)
  obtain ⟨p, r1⟩ := p0
  obtain ⟨p1, hp1, hf1⟩ := (Option.bind_eq_some_iff.mp hf0)
  obtain ⟨na, r2⟩ := p1
  obtain ⟨p2, hp2, hf2⟩ := (Option.bind_eq_some_iff.mp hf1)
  obtain ⟨as, r3⟩ := p2
  obtain ⟨p3, hp3, hf3⟩ := (Option.bind_eq_some_iff.mp hf2)
  obtain ⟨nd, r4⟩ := p3
  obtain ⟨p4, hp4, hf4⟩ := (Option.bind_eq_some_iff.mp hf3)
  obtain ⟨d, r5⟩ := p4
  have h1 : r = encLE 1 p ++ r1 := readLE1_eq hp0
  have h2 : r1 = encCompact na ++ r2 := decCompact_eq r1 (by simpa using hp1)
  have h3 : r2 = as ++ r3 := (takeN_eq hp2).1
  have h4 : r3 = encCompact nd ++ r4 := decCompact_eq r3 (by simpa using hp3)
  have h5 : r4 = d ++ r5 := (takeN_eq hp4).1
  have hfinal : { progIdx := p, accts := as.map UInt8.toNat, data := d } = ix ∧ r5 = r' := by
    simpa using hf4
  obtain ⟨hix, hr'⟩ := hfinal
  have hmap : as = ix.accts.map UInt8.ofNat := by
    rw [← hix]
    exact (map_toNat_map_ofNat as).symm
  have hna : na = ix.accts.length := by
    rw [← (show as.length = na by simpa using (takeN_eq hp2).2)]
    rw [← hix]
    simp
  have hnd : nd = ix.data.length := by
    rw [← (show d.length = nd by simpa using (takeN_eq hp4).2)]
    rw [← hix]
  rw [h1, h2, h3, h4, h5, hmap, hna, hnd, ← hix, hr']
  simp [encIx, List.append_assoc]

/-- The canonical encoding of a header, as `decodeBody` lays it out. -/
def encodeHeader (h : Header) : Bytes :=
  encLE 1 h.numSig ++ encLE 1 h.numROSigned ++ encLE 1 h.numROUnsigned

/-- Reading the keys recovers exactly the key list followed by the tail. -/
theorem readKeys_eq : ∀ (n : Nat) (r : Bytes) (ks : List Pubkey) (r' : Bytes),
    readKeys n r = some (ks, r') → r = ks.flatten ++ r'
  | 0, r, ks, r', h => by
      simp [readKeys] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, r, ks, r', h => by
      simp only [readKeys] at h
      obtain ⟨k0, hp0, hf0⟩ := (Option.bind_eq_some_iff.mp h)
      obtain ⟨k, r1⟩ := k0
      have hk := (takeN_eq hp0).1
      obtain ⟨ks0, hp1, hf1⟩ := (Option.bind_eq_some_iff.mp hf0)
      have hp1' : readKeys n r1 = some (ks0.1, ks0.2) := by simpa using hp1
      have ih := readKeys_eq n r1 ks0.1 ks0.2 hp1'
      have hf1' : some (k :: ks0.1, ks0.2) = some (ks, r') := by simpa using hf1
      simp only [Option.some.injEq] at hf1'
      obtain ⟨rfl, rfl⟩ := hf1'
      rw [hk, ih]
      simp [List.flatten_cons, List.append_assoc]

/-- Reading the instructions recovers the canonical encodings followed by the tail. -/
theorem readIxs_eq : ∀ (n : Nat) (r : Bytes) (ixs : List CIx) (r' : Bytes),
    readIxs n r = some (ixs, r') → r = (ixs.map encIx).flatten ++ r'
  | 0, r, ixs, r', h => by
      simp [readIxs] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, r, ixs, r', h => by
      simp only [readIxs] at h
      obtain ⟨p0, hp0, hf0⟩ := (Option.bind_eq_some_iff.mp h)
      obtain ⟨ix1, r1⟩ := p0
      have hix := readIx_eq hp0
      obtain ⟨p1, hp1, hf1⟩ := (Option.bind_eq_some_iff.mp hf0)
      obtain ⟨ixs0, r1'⟩ := p1
      have hp1' : readIxs n r1 = some (ixs0, r1') := by simpa using hp1
      have ih := readIxs_eq n r1 ixs0 r1' hp1'
      have hf1' : some (ix1 :: ixs0, r1') = some (ixs, r') := by simpa using hf1
      simp only [Option.some.injEq] at hf1'
      obtain ⟨rfl, rfl⟩ := hf1'
      rw [hix, ih]
      simp [List.flatten_cons, List.map_cons, List.append_assoc]

/-- The number of keys read is the count asked for. -/
theorem readKeys_length : ∀ (n : Nat) (r : Bytes) (ks : List Pubkey) (r' : Bytes),
    readKeys n r = some (ks, r') → ks.length = n
  | 0, r, ks, r', h => by
      simp [readKeys] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, r, ks, r', h => by
      simp only [readKeys] at h
      obtain ⟨k0, hp0, hf0⟩ := (Option.bind_eq_some_iff.mp h)
      obtain ⟨k, r1⟩ := k0
      obtain ⟨ks0, hp1, hf1⟩ := (Option.bind_eq_some_iff.mp hf0)
      have hp1' : readKeys n r1 = some (ks0.1, ks0.2) := by simpa using hp1
      have ih := readKeys_length n r1 ks0.1 ks0.2 hp1'
      have hf1' : some (k :: ks0.1, ks0.2) = some (ks, r') := by simpa using hf1
      simp only [Option.some.injEq] at hf1'
      obtain ⟨rfl, rfl⟩ := hf1'
      simp [ih]

/-- The number of instructions read is the count asked for. -/
theorem readIxs_length : ∀ (n : Nat) (r : Bytes) (ixs : List CIx) (r' : Bytes),
    readIxs n r = some (ixs, r') → ixs.length = n
  | 0, r, ixs, r', h => by
      simp [readIxs] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, r, ixs, r', h => by
      simp only [readIxs] at h
      obtain ⟨p0, hp0, hf0⟩ := (Option.bind_eq_some_iff.mp h)
      obtain ⟨ix1, r1⟩ := p0
      obtain ⟨p1, hp1, hf1⟩ := (Option.bind_eq_some_iff.mp hf0)
      obtain ⟨ixs0, r1'⟩ := p1
      have hp1' : readIxs n r1 = some (ixs0, r1') := by simpa using hp1
      have ih := readIxs_length n r1 ixs0 r1' hp1'
      have hf1' : some (ix1 :: ixs0, r1') = some (ixs, r') := by simpa using hf1
      simp only [Option.some.injEq] at hf1'
      obtain ⟨rfl, rfl⟩ := hf1'
      simp [ih]

/-- Decoding the body recovers the canonical encoding of the whole message followed by the tail. -/
theorem decodeBody_eq {r : Bytes} {hdr : Header} {keys : List Pubkey} {bh : Bytes}
    {ixs : List CIx} {r' : Bytes}
    (h : decodeBody r = some (hdr, keys, bh, ixs, r')) :
    r = encodeHeader hdr ++ encCompact keys.length ++ keys.flatten ++ bh ++
      encCompact ixs.length ++ (ixs.map encIx).flatten ++ r' := by
  simp only [decodeBody] at h
  obtain ⟨p0, hp0, hf0⟩ := (Option.bind_eq_some_iff.mp h)
  obtain ⟨s, r1⟩ := p0
  obtain ⟨p1, hp1, hf1⟩ := (Option.bind_eq_some_iff.mp hf0)
  obtain ⟨ros, r2⟩ := p1
  obtain ⟨p2, hp2, hf2⟩ := (Option.bind_eq_some_iff.mp hf1)
  obtain ⟨rou, r3⟩ := p2
  obtain ⟨p3, hp3, hf3⟩ := (Option.bind_eq_some_iff.mp hf2)
  obtain ⟨nk, r4⟩ := p3
  obtain ⟨p4, hp4, hf4⟩ := (Option.bind_eq_some_iff.mp hf3)
  obtain ⟨ks, r5⟩ := p4
  obtain ⟨p5, hp5, hf5⟩ := (Option.bind_eq_some_iff.mp hf4)
  obtain ⟨bh0, r6⟩ := p5
  obtain ⟨p6, hp6, hf6⟩ := (Option.bind_eq_some_iff.mp hf5)
  obtain ⟨ni, r7⟩ := p6
  obtain ⟨p7, hp7, hf7⟩ := (Option.bind_eq_some_iff.mp hf6)
  obtain ⟨ixs0, r8⟩ := p7
  have hcomb : (hdr, keys, bh, ixs, r') =
      ({ numSig := s, numROSigned := ros, numROUnsigned := rou }, ks, bh0, ixs0, r8) := by
    simpa using hf7.symm
  simp only [Prod.mk.injEq] at hcomb
  rcases hcomb with ⟨hhdr, hrest⟩
  rcases hrest with ⟨hkeys, hrest⟩
  rcases hrest with ⟨hbh, hrest⟩
  rcases hrest with ⟨hixs, hr'⟩
  have h1 : r = encLE 1 s ++ r1 := readLE1_eq hp0
  have h2 : r1 = encLE 1 ros ++ r2 := by simpa using readLE1_eq hp1
  have h3 : r2 = encLE 1 rou ++ r3 := by simpa using readLE1_eq hp2
  have h4 : r3 = encCompact nk ++ r4 := decCompact_eq r3 (by simpa using hp3)
  have h5 : r4 = ks.flatten ++ r5 := readKeys_eq nk r4 ks r5 hp4
  have h6 : r5 = bh0 ++ r6 := (takeN_eq hp5).1
  have h7 : r6 = encCompact ni ++ r7 := decCompact_eq r6 (by simpa using hp6)
  have h8 : r7 = (ixs0.map encIx).flatten ++ r8 := readIxs_eq ni r7 ixs0 r8 hp7
  have hnk : nk = ks.length := (readKeys_length nk r4 ks r5 hp4).symm
  have hni : ni = ixs0.length := (readIxs_length ni r7 ixs0 r8 hp7).symm
  calc
    r = encLE 1 s ++ (encLE 1 ros ++ (encLE 1 rou ++
        (encCompact nk ++ (ks.flatten ++ (bh0 ++ (encCompact ni ++
          ((ixs0.map encIx).flatten ++ r8))))))):= by
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
    _ = encodeHeader hdr ++ encCompact keys.length ++ keys.flatten ++ bh ++
        encCompact ixs.length ++ (ixs.map encIx).flatten ++ r' := by
      simp [encodeHeader, List.append_assoc, hhdr, hkeys, hbh, hixs, hr', hnk, hni]
/-- The canonical encoding of a message: a version tag for v0, then the body, then a zero lookup count. -/
def encodeMessage (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
    encodeHeader m.header ++
    encCompact m.keys.length ++ m.keys.flatten ++
    m.blockhash ++
    encCompact m.ixs.length ++ (m.ixs.map encIx).flatten ++
    (if m.versioned then [0x00] else [])

/-- If `decCompact` reads a nonzero count, the lookup tail is not successful. -/
theorem lookupsTail_ne_ok_of_ne_zero {r : Bytes} {n : Nat} {r' : Bytes}
    (h : decCompact r = some (n, r')) (hn : n ≠ 0) : lookupsTail r ≠ .ok () := by
  simp only [lookupsTail]
  rw [h]
  cases n with
  | zero => exfalso; exact hn rfl
  | succ k => simp

/-- A successful lookup-tail is exactly a single zero byte. -/
theorem lookupsTail_eq {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0x00] := by
  cases r with
  | nil => simp [lookupsTail, decCompact] at h
  | cons b0 r0 =>
    by_cases hb0 : b0 < 0x80
    · have hdec : decCompact (b0 :: r0) = some (b0.toNat, r0) := by simp [decCompact, hb0]
      by_cases hb00 : b0 = 0
      · subst b0
        cases r0 with
        | nil => rfl
        | cons b1 r1 => simp [lookupsTail, decCompact, hb0] at h
      · have hn : b0.toNat ≠ 0 := by
          intro hz
          exact hb00 (UInt8.toNat_inj.mp hz)
        exact absurd h (lookupsTail_ne_ok_of_ne_zero hdec hn)
    · cases r0 with
      | nil => simp [lookupsTail, decCompact, hb0] at h
      | cons b1 r1 =>
        by_cases hb1 : b1 < 0x80
        · by_cases hb10 : b1 = 0
          · simp [lookupsTail, decCompact, hb0, hb1, hb10] at h
          · have hdec : decCompact (b0 :: b1 :: r1) =
                some (b0.toNat - 0x80 + 128 * b1.toNat, r1) := by
              simp [decCompact, hb0, hb1, hb10]
            have hb1n : 0 < b1.toNat := by
              apply Nat.pos_of_ne_zero
              intro hz
              exact hb10 (UInt8.toNat_inj.mp hz)
            have hn : b0.toNat - 0x80 + 128 * b1.toNat ≠ 0 := by omega
            exact absurd h (lookupsTail_ne_ok_of_ne_zero hdec hn)
        · cases r1 with
          | nil => simp [lookupsTail, decCompact, hb0, hb1] at h
          | cons b2 r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [lookupsTail, decCompact, hb0, hb1, hb2] at h
            · have hdec : decCompact (b0 :: b1 :: b2 :: r2) =
                  some (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat, r2) := by
                simp [decCompact, hb0, hb1, hb2]
              have hb2n : 0 < b2.toNat := by
                apply Nat.pos_of_ne_zero
                intro hz
                exact hb2 (Or.inl (UInt8.toNat_inj.mp hz))
              have hn : b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat ≠ 0 := by omega
              exact absurd h (lookupsTail_ne_ok_of_ne_zero hdec hn)

/-- Decoding a message recovers its canonical encoding. -/
theorem decodeMessage_eq {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) : b = encodeMessage m := by
  cases b with
  | nil =>
    simp only [decodeMessage, Bind.bind, Except.bind, Except.pure, pure, need] at h
    cases h
  | cons b0 r0 =>
    simp only [decodeMessage, Bind.bind, Except.bind, Except.pure, pure, need] at h
    by_cases hb0 : b0 < 0x80
    · rw [if_pos hb0] at h
      cases db : decodeBody (b0 :: r0) with
      | none => simp [db] at h
      | some t =>
        obtain ⟨hdr, keys, bh, ixs, r3⟩ := t
        simp [db] at h
        by_cases hr3 : r3 = []
        · subst r3
          simp at h
          have hm : m = { versioned := false, header := hdr, keys := keys, blockhash := bh, ixs := ixs } := by
            simpa using h.symm
          rw [decodeBody_eq db, hm]
          simp [encodeMessage, encodeHeader]
        · exfalso; simp [db, hr3] at h
    · by_cases hb080 : b0 = 0x80
      · rw [if_neg hb0, if_pos hb080] at h
        cases db : decodeBody r0 with
        | none => simp [db] at h
        | some t =>
          obtain ⟨hdr, keys, bh, ixs, r3⟩ := t
          simp [db] at h
          cases lt : lookupsTail r3 with
          | ok _ =>
            obtain hr3 : r3 = [0x00] := lookupsTail_eq lt
            simp [lt] at h
            have hm : m = { versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs } := by
              simpa using h.symm
            rw [show b0 :: r0 = [0x80] ++ r0 by rw [hb080]; simp, decodeBody_eq db, hm, hr3]
            simp [encodeMessage, encodeHeader]
          | error e => exfalso; simp [lt] at h
      · exfalso
        simp [decodeMessage, hb0, hb080] at h

/-- Decoding a transaction splits it into the compact-u16 signature count, the signatures, and the message. -/
theorem decodeTx_decomp {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs body, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧ body = encodeMessage m := by
  simp only [decodeTx, Bind.bind, Except.bind, Except.pure, pure, need] at h
  generalize hd : decCompact b = v
  cases v with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨ns, r⟩ := p
    simp [hd] at h
    generalize hd2 : takeN (64 * ns) r = v2
    cases v2 with
    | none => simp [hd2] at h
    | some q =>
      obtain ⟨sigs, r'⟩ := q
      simp [hd2] at h
      generalize hd3 : decodeMessage r' = v3
      cases v3 with
      | error e => simp [hd3] at h
      | ok m0 =>
        simp [hd3] at h
        have hn : ns = m0.header.numSig := by
          by_cases hne : ns = m0.header.numSig
          · exact hne
          · exfalso
            simp [hne] at h
        have hm0 : m0 = m := by simpa [hn] using h
        have h1 : b = encCompact ns ++ r := decCompact_eq b hd
        have h2 : r = sigs ++ r' := (takeN_eq hd2).1
        have hsigs : sigs.length = 64 * ns := (takeN_eq hd2).2
        have h3 : r' = encodeMessage m0 := decodeMessage_eq hd3
        have hns : ns = m.header.numSig := by rw [hn, hm0]
        refine ⟨sigs, encodeMessage m, ?_, ?_, rfl⟩
        · rw [hns] at hsigs
          exact hsigs
        · simp only [h1, h2, h3, hns, hm0, List.append_assoc]

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, body, hsigs, hb, hbody_eq⟩ := decodeTx_decomp h
  obtain ⟨sigs', body', hsigs', hb', hbody'_eq⟩ := decodeTx_decomp h'
  have hbody : body = body' := by rw [hbody_eq, hbody'_eq]
  refine ⟨sigs, sigs', body, hsigs, hsigs', hb, ?_⟩
  rw [← hbody] at hb'
  exact hb'
