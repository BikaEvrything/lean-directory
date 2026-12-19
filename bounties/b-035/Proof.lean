import LeanGuard

open LeanGuard


theorem decLE_lt (bs : Bytes) : decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [decLE, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    omega

theorem encLE_self (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hn1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by
      rw [Nat.add_comm, Nat.mul_add_mod]; simp
    have hn2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [encLE, List.length_cons, decLE, hn1, hn2]
    rw [ih, UInt8.ofNat_toNat]

theorem takeN_some {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  simp only [takeN] at h
  split at h
  · rename_i hle
    have h' : bs.take w = k ∧ bs.drop w = r := by simpa using h
    have hk : k = bs.take w := h'.1.symm
    have hr : r = bs.drop w := h'.2.symm
    rw [hk, hr]
    constructor
    · simp [hle]
    · exact (List.take_append_drop w bs).symm
  · rename_i hne
    cases h

theorem readLE_eq_takeN {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) :
    ∃ k r', takeN w bs = some (k, r') ∧ r' = r ∧ decLE k = n := by
  rw [readLE] at h
  obtain ⟨a, hk, ha⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k, r'⟩ := a
  have hdec : decLE k = n ∧ r' = r := by simpa using ha
  exact ⟨k, r', hk, hdec.2, hdec.1⟩

theorem readLE_lt {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w := by
  obtain ⟨k, r', hk, r'r, hdec⟩ := readLE_eq_takeN h
  rw [r'r] at hk
  have hklen : k.length = w := (takeN_some hk).1
  have := decLE_lt k
  rw [hdec] at this
  simpa [hklen] using this

theorem readLE_canonical {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) (hn : n < 256 ^ w) : bs = encLE w n ++ r := by
  obtain ⟨k, r', hk, r'r, hdec⟩ := readLE_eq_takeN h
  rw [r'r] at hk
  have hbs : bs = k ++ r := (takeN_some hk).2
  have hklen : k.length = w := (takeN_some hk).1
  have hk_eq : k = encLE w n := by
    have hself := encLE_self k
    rw [hklen, hdec] at hself
    exact hself.symm
  rw [hbs, hk_eq]

/-- One little-endian read followed by `done`: the bytes are the canonical encoding and the value is in range. -/
theorem readLE_done_canonical {w : Nat} {tail : Bytes} {f : Nat → Op} {op : Op}
    (h : (readLE w tail).bind (fun p => done (f p.1) p.2) = some op) :
    ∃ n, tail = encLE w n ∧ n < 256 ^ w ∧ op = f n := by
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨p, hp1, hp2⟩
  rcases p with ⟨n, r'⟩
  simp only [done] at hp2
  split at hp2
  · rename_i hne
    have hf' : op = f n := by simpa using hp2.symm
    subst r'
    have hn : n < 256 ^ w := readLE_lt hp1
    exact ⟨n, by simpa using readLE_canonical hp1 hn, hn, hf'⟩
  · rename_i hfalse
    cases hp2

/-- One fixed-length read followed by `done`. -/
theorem takeN_done_canonical {w : Nat} {tail : Bytes} {f : Bytes → Op} {op : Op}
    (h : (takeN w tail).bind (fun p => done (f p.1) p.2) = some op) :
    ∃ k, tail = k ∧ k.length = w ∧ op = f k := by
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨p, hp1, hp2⟩
  rcases p with ⟨k, r'⟩
  simp only [done] at hp2
  split at hp2
  · rename_i hne
    have hf' : op = f k := by simpa using hp2.symm
    have hk := (takeN_some hp1)
    subst r'
    exact ⟨k, by simpa using hk.2, hk.1, hf'⟩
  · rename_i hfalse
    cases hp2

/-- Two little-endian reads followed by `done`. -/
theorem readLE2_done_canonical {w1 w2 : Nat} {tail : Bytes} {f : Nat → Nat → Op} {op : Op}
    (h : (readLE w1 tail).bind (fun p => (readLE w2 p.2).bind (fun q => done (f p.1 q.1) q.2)) = some op) :
    ∃ a b, tail = encLE w1 a ++ encLE w2 b ∧ a < 256 ^ w1 ∧ b < 256 ^ w2 ∧ op = f a b := by
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨p, hp1, hp2⟩
  rcases p with ⟨a1, r1⟩
  simp only [Option.bind_eq_some_iff] at hp2
  rcases hp2 with ⟨q, hq1, hq2⟩
  rcases q with ⟨a2, r2⟩
  simp only [done] at hq2
  split at hq2
  · rename_i hne
    subst r2
    have h1 : readLE w1 tail = some (a1, r1) := by simpa using hp1
    have h2 : readLE w2 r1 = some (a2, []) := by simpa using hq1
    have hn1 : a1 < 256 ^ w1 := readLE_lt h1
    have hn2 : a2 < 256 ^ w2 := readLE_lt h2
    have hcanon1 : tail = encLE w1 a1 ++ r1 := by simpa using readLE_canonical h1 hn1
    have hcanon2 : r1 = encLE w2 a2 := by simpa using readLE_canonical h2 hn2
    exact ⟨a1, a2, by rw [hcanon1, hcanon2], hn1, hn2, by simpa using hq2.symm⟩
  · rename_i hfalse
    cases hq2

/-- `decodeOptKey` on a list that must end right after the key: the encoding and the key length. -/
theorem decodeOptKey_nil {tail : Bytes} {k : Option Pubkey}
    (h : decodeOptKey tail = some (k, [])) :
    tail = (match k with | none => [0] | some key => 1 :: key) ∧
      (k = none ∨ ∃ key, k = some key ∧ key.length = 32) := by
  cases tail with
  | nil => simp [decodeOptKey] at h
  | cons b bs =>
    by_cases hb0 : b = 0
    · subst b
      change some (none, bs) = some (k, []) at h
      simp at h
      rcases h with ⟨hk, hb⟩
      subst hk
      subst hb
      simp
    · by_cases hb1 : b = 1
      · subst b
        change (takeN 32 bs).map (fun p => (some p.1, p.2)) = some (k, []) at h
        obtain ⟨a, ha1, ha2⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨key, r2⟩ := a
        simp at ha2
        rcases ha2 with ⟨hk, hr2⟩
        subst hk
        subst hr2
        have hk' := (takeN_some ha1)
        exact ⟨by simp [hk'.2], Or.inr ⟨key, rfl, hk'.1⟩⟩
      · simp [decodeOptKey, hb0, hb1] at h


theorem bound8 {n : Nat} (h : n < 256 ^ 8) : n < 2 ^ 64 := by
  have h2 : 256 ^ 8 = 2 ^ 64 := by decide
  rw [h2] at h
  exact h
theorem bound4 {n : Nat} (h : n < 256 ^ 4) : n < 2 ^ 32 := by
  have h2 : 256 ^ 4 = 2 ^ 32 := by decide
  rw [h2] at h
  exact h
theorem bound1 {n : Nat} (h : n < 256) : n < 2 ^ 8 := by
  have h2 : 256 = 2 ^ 8 := by decide
  rw [h2] at h
  exact h

theorem tokSetAuthority_wellFormed {t : Nat} {k : Option Pubkey} (ht : t < 256)
    (hk : k = none ∨ ∃ key, k = some key ∧ key.length = 32) : (Op.tokSetAuthority t k).WellFormed := by
  rcases hk with hk | ⟨key, hk, hklen⟩
  · simp [Op.WellFormed, bound1 ht, hk]
  · rw [hk]
    simp [Op.WellFormed, bound1 ht, hklen]

theorem decodeToken_canonical (d : Bytes) (op : Op) (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  simp only [decodeToken] at h
  split at h
  · rename_i r
    obtain ⟨n, hr, hn, hop⟩ := readLE_done_canonical (f := fun n => (.tokTransfer n)) h
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed, bound8 hn], by simp [hr, encodeOp]⟩
  · rename_i r
    obtain ⟨a, b, hr, ha, hb, hop⟩ := readLE2_done_canonical (f := fun a b => (.tokTransferChecked a b)) h
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed, bound8 ha, bound1 hb], by simp [hr, encodeOp]⟩
  · rename_i r
    obtain ⟨n, hr, hn, hop⟩ := readLE_done_canonical (f := fun n => (.tokApprove n)) h
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed, bound8 hn], by simp [hr, encodeOp]⟩
  · rename_i r
    obtain ⟨a, b, hr, ha, hb, hop⟩ := readLE2_done_canonical (f := fun a b => (.tokApproveChecked a b)) h
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed, bound8 ha, bound1 hb], by simp [hr, encodeOp]⟩
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨p, hp1, hp2⟩
    rcases p with ⟨t, r1⟩
    rcases hp2 with ⟨q, hq1, hq2⟩
    rcases q with ⟨k, r2⟩
    simp only [done] at hq2
    split at hq2
    · rename_i hne
      have hop : op = .tokSetAuthority t k := by simpa using hq2.symm
      subst r2
      have ht : t < 256 := readLE_lt hp1
      have hcanon1 : r = encLE 1 t ++ r1 := by simpa using readLE_canonical hp1 ht
      obtain ⟨hcanon2, hklen⟩ := decodeOptKey_nil hq1
      rw [hop]
      refine ⟨rfl, tokSetAuthority_wellFormed ht hklen, ?_⟩
      rcases hklen with hk | ⟨key, hk, hklen⟩
      · subst k
        have hr1 : r1 = [0] := by simpa using hcanon2
        rw [hcanon1, hr1]
        simp [encodeOp]
      · subst k
        have hr1 : r1 = 1 :: key := by simpa using hcanon2
        rw [hcanon1, hr1]
        simp [encodeOp]
    · rename_i hfalse
      cases hq2
  · rename_i r
    simp only [done] at h
    split at h
    · rename_i hne
      have hop : op = .tokClose := by simpa using h.symm
      subst r
      rw [hop]
      exact ⟨rfl, by simp [Op.WellFormed], by simp [encodeOp]⟩
    · rename_i hfalse
      cases h
  · rename_i r
    obtain ⟨n, hr, hn, hop⟩ := readLE_done_canonical (f := fun n => (.tokBurn n)) h
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed, bound8 hn], by simp [hr, encodeOp]⟩
  · rename_i r
    obtain ⟨a, b, hr, ha, hb, hop⟩ := readLE2_done_canonical (f := fun a b => (.tokBurnChecked a b)) h
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed, bound8 ha, bound1 hb], by simp [hr, encodeOp]⟩
  · rename_i hnone
    cases h


theorem decodeSystem_canonical (d : Bytes) (op : Op) (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  simp only [decodeSystem] at h
  split at h
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨a, ha1, ha2⟩
    rcases a with ⟨n, r'⟩
    simp only [done] at ha2
    split at ha2
    · rename_i hne
      have hop : op = .sysTransfer n := by simpa using ha2.symm
      subst r'
      have hn : n < 256 ^ 8 := readLE_lt ha1
      have hcanon : r = encLE 8 n := by simpa using readLE_canonical ha1 hn
      rw [hop]
      exact ⟨rfl, by simp [Op.WellFormed, bound8 hn], by simp [hcanon, encodeOp]⟩
    · rename_i hfalse
      cases ha2
  · rename_i hnone
    cases h

theorem decodeComputeBudget_canonical (d : Bytes) (op : Op) (h : decodeOp .computeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  simp only [decodeOp, decodeComputeBudget] at h
  split at h
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨a, ha1, ha2⟩
    rcases a with ⟨u, r'⟩
    simp only [done] at ha2
    split at ha2
    · rename_i hne
      have hop : op = .cuLimit u := by simpa using ha2.symm
      subst r'
      have hu : u < 256 ^ 4 := readLE_lt ha1
      have hcanon : r = encLE 4 u := by simpa using readLE_canonical ha1 hu
      rw [hop]
      exact ⟨rfl, by simp [Op.WellFormed, bound4 hu], by simp [hcanon, encodeOp]⟩
    · rename_i hfalse
      cases ha2
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨a, ha1, ha2⟩
    rcases a with ⟨p0, r'⟩
    simp only [done] at ha2
    split at ha2
    · rename_i hne
      have hop : op = .cuPrice p0 := by simpa using ha2.symm
      subst r'
      have hp : p0 < 256 ^ 8 := readLE_lt ha1
      have hcanon : r = encLE 8 p0 := by simpa using readLE_canonical ha1 hp
      rw [hop]
      exact ⟨rfl, by simp [Op.WellFormed, bound8 hp], by simp [hcanon, encodeOp]⟩
    · rename_i hfalse
      cases ha2
  · rename_i hnone
    cases h

theorem decodeAta_canonical (d : Bytes) (op : Op) (h : decodeOp .ata d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  simp only [decodeOp, decodeAta] at h
  split at h
  · rename_i r
    have hop : op = .ataCreateIdempotent := by simpa using h.symm
    rw [hop]
    exact ⟨rfl, by simp [Op.WellFormed], by simp [encodeOp]⟩
  · rename_i hnone
    cases h

theorem decodeMemo_canonical (d : Bytes) (op : Op) (h : decodeOp .memo d = some op) :
    op.kind = .memo ∧ op.WellFormed ∧ encodeOp op = d := by
  simp only [decodeOp] at h
  have hop : op = .memo d := by simpa using h.symm
  rw [hop]
  exact ⟨rfl, by simp [Op.WellFormed], by rfl⟩

theorem decodeEsc_canonical (d : Bytes) (e : EscOp) (h : decodeEsc d = some e) :
    (Op.esc e).WellFormed ∧ encodeOp (Op.esc e) = d := by
  simp only [decodeEsc] at h
  split at h
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨p1, hp1, hp2⟩
    rcases p1 with ⟨a, r'⟩
    simp only [done] at hp2
    split at hp2
    · rename_i hne
      have hop : e = .openEscrow a := by simpa using hp2.symm
      subst r'
      have ha : a.length = 284 := (takeN_some hp1).1
      have hcanon : r = a := by simpa using (takeN_some hp1).2
      rw [hop]
      exact ⟨by simp [Op.WellFormed, ha], by simp [hcanon, encodeOp]⟩
    · rename_i hfalse
      cases hp2
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨p1, hp1, hp2⟩
    rcases p1 with ⟨h0, r'⟩
    simp only [done] at hp2
    split at hp2
    · rename_i hne
      have hop : e = .commit h0 := by simpa using hp2.symm
      subst r'
      have hh : h0.length = 32 := (takeN_some hp1).1
      have hcanon : r = h0 := by simpa using (takeN_some hp1).2
      rw [hop]
      exact ⟨by simp [Op.WellFormed, hh], by simp [hcanon, encodeOp]⟩
    · rename_i hfalse
      cases hp2
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨p1, hp1, hp2⟩
    rcases p1 with ⟨ph, r1⟩
    simp only [Option.bind_eq_some_iff] at hp2
    rcases hp2 with ⟨p2, hp2a, hp2b⟩
    rcases p2 with ⟨pay, r2⟩
    simp only [Option.bind_eq_some_iff] at hp2b
    rcases hp2b with ⟨p3, hp3a, hp3b⟩
    rcases p3 with ⟨salt, r3⟩
    simp only [Option.bind_eq_some_iff] at hp3b
    rcases hp3b with ⟨p4, hp4a, hp4b⟩
    rcases p4 with ⟨n, r4⟩
    simp only [Option.bind_eq_some_iff] at hp4b
    rcases hp4b with ⟨p5, hp5a, hp5b⟩
    rcases p5 with ⟨proof, r5⟩
    simp only [Option.bind_eq_some_iff] at hp5b
    rcases hp5b with ⟨p6, hp6a, hp6b⟩
    rcases p6 with ⟨pv, r6⟩
    simp only [done] at hp6b
    split at hp6b
    · rename_i hne
      have hop : e = .release ph pay salt proof pv := by simpa using hp6b.symm
      subst r6
      have hn : n < 256 ^ 4 := readLE_lt hp4a
      have hc1 : r = ph ++ r1 := (takeN_some hp1).2
      have hc2 : r1 = pay ++ r2 := (takeN_some hp2a).2
      have hc3 : r2 = salt ++ r3 := (takeN_some hp3a).2
      have hc4 : r3 = encLE 4 n ++ r4 := by simpa using readLE_canonical hp4a hn
      have hc5 : r4 = proof ++ r5 := (takeN_some hp5a).2
      have hc6 : r5 = pv := by simpa using (takeN_some hp6a).2
      have hlen : proof.length = n := (takeN_some hp5a).1
      rw [hop]
      refine ⟨?_, ?_⟩
      · simp [Op.WellFormed, (takeN_some hp1).1, (takeN_some hp2a).1, (takeN_some hp3a).1,
          hlen, bound4 hn, (takeN_some hp6a).1]
      · simp [hc1, hc2, hc3, hc4, hc5, hc6, hlen, encodeOp]
    · rename_i hfalse
      cases hp6b
  · rename_i r
    have hop : e = .withdraw := by simpa using h.symm
    rw [hop]
    exact ⟨by simp [Op.WellFormed], by simp [encodeOp]⟩
  · rename_i r
    have hop : e = .closeCommitment := by simpa using h.symm
    rw [hop]
    exact ⟨by simp [Op.WellFormed], by simp [encodeOp]⟩
  · rename_i r
    simp only [Bind.bind] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨p1, hp1, hp2⟩
    rcases p1 with ⟨k, r'⟩
    simp only [done] at hp2
    split at hp2
    · rename_i hne
      have hop : e = .rotateAttestor k := by simpa using hp2.symm
      subst r'
      have hk : k.length = 32 := (takeN_some hp1).1
      have hcanon : r = k := by simpa using (takeN_some hp1).2
      rw [hop]
      exact ⟨by simp [Op.WellFormed, hk], by simp [hcanon, encodeOp]⟩
    · rename_i hfalse
      cases hp2
  · rename_i hnone
    cases h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact decodeSystem_canonical d op h
  | token => exact decodeToken_canonical d op h
  | computeBudget => exact decodeComputeBudget_canonical d op h
  | escrow =>
    simp only [decodeOp] at h
    obtain ⟨e, he, heq⟩ := Option.map_eq_some_iff.mp h
    rw [← heq]
    obtain ⟨hwf, heq'⟩ := decodeEsc_canonical d e he
    exact ⟨rfl, hwf, heq'⟩
  | ata => exact decodeAta_canonical d op h
  | memo => exact decodeMemo_canonical d op h
