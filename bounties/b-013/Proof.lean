import FoundraSpendQuota

open LeanSVM LeanSVM.Verify
open Foundra.SpendQuota

private theorem inSpan_add_of_inSpan {base off len : UInt64}
    (hfit : base.toNat + 72 ≤ 2 ^ 64) (hlen : off.toNat + len.toNat ≤ 72) (hpos : 0 < len.toNat) :
    ∀ x, inSpan (base + off) len x → inSpan base 72 x := by
  intro x hx
  unfold inSpan at hx ⊢
  have hnowrap : base.toNat + off.toNat < 2 ^ 64 := by omega
  rw [u64_add_toNat_noWrap hnowrap] at hx
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) hx.1, ?_⟩
  exact Nat.lt_of_lt_of_le hx.2 (by simpa [Nat.add_assoc] using Nat.add_le_add_left hlen (base.toNat))

private theorem inSpan_dataPtr_add (quota off len : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hlen : off.toNat + len.toNat ≤ 72) (hpos : 0 < len.toNat) :
    ∀ x, inSpan (AccountView.dataPtr quota + off) len x →
      (fun x => inSpan (AccountView.dataPtr quota) 72 x) x := by
  intro x hx
  exact inSpan_add_of_inSpan hfit hlen hpos x hx

private theorem inSpan_writeData_span (quota off : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) (h : off.toNat + 8 ≤ 72) :
    ∀ x, inSpan (quota + (ABI.accDataOffset + off)) 8 x →
      (fun x => inSpan (AccountView.dataPtr quota) 72 x) x := by
  intro x hx
  have hx' : inSpan (AccountView.dataPtr quota + off) 8 x := by
    simpa [AccountView.dataPtr, UInt64.add_assoc] using hx
  exact inSpan_dataPtr_add quota off 8 hfit h (by decide) x hx'

private theorem fits_pubkeyCopy (quota : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    (AccountView.dataPtr quota + authorityOffset).toNat + 32 ≤ 2 ^ 64 := by
  have h8 : authorityOffset.toNat = 8 := by decide
  have hnowrap : (AccountView.dataPtr quota).toNat + authorityOffset.toNat < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnowrap]
  omega

private theorem fits_writeDataU64 (quota off : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) (h : off.toNat + 8 ≤ 72) :
    (quota + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64 := by
  have h' : (AccountView.dataPtr quota + off).toNat + 8 ≤ 2 ^ 64 := by
    have hnowrap : (AccountView.dataPtr quota).toNat + off.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnowrap]
    omega
  simpa [AccountView.dataPtr, UInt64.add_assoc] using h'

private theorem writesWithin_writeDataU64_quota (quota off v : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) (h : off.toNat + 8 ≤ 72) :
    WritesWithin (fun x => inSpan (AccountView.dataPtr quota) 72 x)
      (AccountView.writeDataU64 quota off v) := by
  apply WritesWithin.weaken
    (R1 := inSpan (quota + (ABI.accDataOffset + off)) 8)
    (R2 := fun x => inSpan (AccountView.dataPtr quota) 72 x)
  · intro x hx
    exact inSpan_writeData_span quota off hfit h x hx
  · exact WritesWithin.writeDataU64 quota off v (fits_writeDataU64 quota off hfit h)

private theorem pureM_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (reserve budget perRequest reserved expected sequence amount) := by
  intro s a s' h
  unfold reserve at h
  split at h
  · exfalso; simp at h
  · split at h
    · exfalso; simp at h
    · split at h
      · exfalso; simp at h
      · split at h
        · exfalso; simp at h
        · cases h
          rfl

private theorem writesWithin_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (fun x => inSpan (AccountView.dataPtr quota) 72 x)
      (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine WritesWithin.bind ?_ ?_
  · exact WritesWithin.of_pureM_any _ (PureM.requireSigner quota)
  · intro _
    refine WritesWithin.bind ?_ ?_
    · exact WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)
    · intro version
      refine WritesWithin.bind ?_ ?_
      · exact WritesWithin.require _ (version == 0) Err.accountAlreadyInitialized
      · intro _
        refine WritesWithin.bind ?_ ?_
        · exact WritesWithin.require _ (perRequest != 0 && decide (perRequest ≤ budget)) Err.invalidArgument
        · intro _
          refine WritesWithin.bind ?_ ?_
          · apply WritesWithin.weaken
              (R1 := inSpan (quota.dataPtr + authorityOffset) 32)
              (R2 := fun x => inSpan (AccountView.dataPtr quota) 72 x)
            · intro x hx
              exact inSpan_dataPtr_add quota authorityOffset 32 hfit (by decide) (by decide) x hx
            · exact WritesWithin.pubkeyCopy _ _ (fits_pubkeyCopy quota hfit)
          · intro _
            refine WritesWithin.bind ?_ ?_
            · exact writesWithin_writeDataU64_quota quota budgetOffset budget hfit (by decide)
            · intro _
              refine WritesWithin.bind ?_ ?_
              · exact writesWithin_writeDataU64_quota quota perRequestOffset perRequest hfit (by decide)
              · intro _
                refine WritesWithin.bind ?_ ?_
                · exact writesWithin_writeDataU64_quota quota reservedOffset 0 hfit (by decide)
                · intro _
                  refine WritesWithin.bind ?_ ?_
                  · exact writesWithin_writeDataU64_quota quota sequenceOffset 1 hfit (by decide)
                  · intro _
                    exact writesWithin_writeDataU64_quota quota 0 1 hfit (by decide)

private theorem writesWithin_reserveQuota (quota authority : AccountView) (sequence amount : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (fun x => inSpan (AccountView.dataPtr quota) 72 x)
      (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine WritesWithin.bind ?_ ?_
  · exact WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)
  · intro version
    refine WritesWithin.bind ?_ ?_
    · exact WritesWithin.require _ (version == 1) Err.uninitializedAccount
    · intro _
      refine WritesWithin.bind ?_ ?_
      · exact WritesWithin.of_pureM_any _ (PureM.requireKeyEq (quota.dataPtr + authorityOffset) authority.keyPtr Err.incorrectProgramId)
      · intro _
        refine WritesWithin.bind ?_ ?_
        · exact WritesWithin.of_pureM_any _ (PureM.readDataU64 quota budgetOffset)
        · intro budget
          refine WritesWithin.bind ?_ ?_
          · exact WritesWithin.of_pureM_any _ (PureM.readDataU64 quota perRequestOffset)
          · intro perRequest
            refine WritesWithin.bind ?_ ?_
            · exact WritesWithin.of_pureM_any _ (PureM.readDataU64 quota reservedOffset)
            · intro reserved
              refine WritesWithin.bind ?_ ?_
              · exact WritesWithin.of_pureM_any _ (PureM.readDataU64 quota sequenceOffset)
              · intro expected
                refine WritesWithin.bind ?_ ?_
                · exact WritesWithin.of_pureM_any _ (pureM_reserve budget perRequest reserved expected sequence amount)
                · intro tf
                  rcases tf with ⟨total, following⟩
                  refine WritesWithin.bind ?_ ?_
                  · exact writesWithin_writeDataU64_quota quota reservedOffset total hfit (by decide)
                  · intro _
                    exact writesWithin_writeDataU64_quota quota sequenceOffset following hfit (by decide)

private def postQuota (quota authority : AccountView) (ix : ByteSlice) (pid : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  quota.requireNonDup
  authority.requireNonDup
  quota.requireWritable
  authority.requireSigner
  requireKeyEq quota.ownerPtr pid Err.illegalOwner
  let size ← quota.dataLen
  SolanaM.require (size == quotaSize) Err.invalidAccountData
  let operation ← loadU64 ix.ptr
  let first ← loadU64 ix.ptr 8
  let second ← loadU64 ix.ptr 16
  if operation == 1 then initializeQuota quota authority first second
  else if operation == 2 then reserveQuota quota authority first second
  else SolanaM.fail Err.invalidInstructionData

private theorem writesWithin_postQuota (quota authority : AccountView) (ix : ByteSlice) (pid : Ptr)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (fun x => inSpan (AccountView.dataPtr quota) 72 x)
      (postQuota quota authority ix pid) := by
  unfold postQuota
  refine WritesWithin.bind ?_ ?_
  · exact WritesWithin.require _ (ix.len == 24) Err.invalidInstructionData
  · intro _
    refine WritesWithin.bind ?_ ?_
    · exact WritesWithin.of_pureM_any _ (PureM.requireNonDup quota)
    · intro _
      refine WritesWithin.bind ?_ ?_
      · exact WritesWithin.of_pureM_any _ (PureM.requireNonDup authority)
      · intro _
        refine WritesWithin.bind ?_ ?_
        · exact WritesWithin.of_pureM_any _ (PureM.requireWritable quota)
        · intro _
          refine WritesWithin.bind ?_ ?_
          · exact WritesWithin.of_pureM_any _ (PureM.requireSigner authority)
          · intro _
            refine WritesWithin.bind ?_ ?_
            · exact WritesWithin.of_pureM_any _ (PureM.requireKeyEq quota.ownerPtr pid Err.illegalOwner)
            · intro _
              refine WritesWithin.bind ?_ ?_
              · exact WritesWithin.of_pureM_any _ (PureM.dataLen quota)
              · intro size
                refine WritesWithin.bind ?_ ?_
                · exact WritesWithin.require _ (size == quotaSize) Err.invalidAccountData
                · intro _
                  refine WritesWithin.bind ?_ ?_
                  · exact WritesWithin.of_pureM_any _ (PureM.loadU64 ix.ptr 0)
                  · intro operation
                    refine WritesWithin.bind ?_ ?_
                    · exact WritesWithin.of_pureM_any _ (PureM.loadU64 ix.ptr 8)
                    · intro first
                      refine WritesWithin.bind ?_ ?_
                      · exact WritesWithin.of_pureM_any _ (PureM.loadU64 ix.ptr 16)
                      · intro second
                        refine WritesWithin.cond (operation == 1) ?_ ?_
                        · intro _
                          exact writesWithin_initializeQuota quota authority first second hfit
                        · intro _
                          refine WritesWithin.cond (operation == 2) ?_ ?_
                          · intro _
                            exact writesWithin_reserveQuota quota authority first second hfit
                          · intro _
                            exact WritesWithin.fail _ Err.invalidInstructionData

/-- If `parse2` succeeds, the first parsed account is the input's first account. -/
private theorem parse2_first (input : Ptr) {quota authority : AccountView} {ix : ByteSlice} {pid : Ptr}
    {s s' : SvmState} (h : Input.parse2 input s = .ok (quota, authority, ix, pid) s') :
    quota = Input.firstAccount input := by
  unfold Input.parse2 at h
  simp only [SolanaM.bind, SolanaM.pure, Pure.pure, SolanaM.require, Bind.bind] at h
  symm at h
  cases hnum : Input.numAccounts input s
  · rw [hnum] at h
    simp only [] at h
    split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · injection h with h1 h2
              exact congrArg Prod.fst h1
            · exfalso
              cases h
          · exfalso
            cases h
        · exfalso
          cases h
      · exfalso
        cases h
    · exfalso
      cases h
  · rw [hnum] at h
    exfalso
    cases h

/-- Decomposing the parse2 bind: the first parsed account is the input's first account. -/
private theorem WritesWithin.bind_parse2_match {R : UInt64 → Prop} (input : Ptr)
    (f : AccountView → AccountView → ByteSlice → Ptr → SolanaM Unit)
    (hf : ∀ quota authority ix pid, quota = Input.firstAccount input →
      WritesWithin R (f quota authority ix pid)) :
    WritesWithin R (Input.parse2 input >>= fun t => match t with
      | (quota, authority, ix, pid) => f quota authority ix pid) := by
  intro s a s' hok
  rcases (bind_ok_iff (m := Input.parse2 input)
      (f := fun t => match t with | (quota, authority, ix, pid) => f quota authority ix pid)
      (b := a) (s := s) (s' := s')).mp hok with ⟨t, s1, hparse, hf'⟩
  rcases t with ⟨quota, authority, ix, pid⟩
  have hq : quota = Input.firstAccount input := parse2_first input hparse
  have hpure : memEqOutside s1.mem s.mem R := by
    have hEq : s1 = s := PureM.parse2 input s (quota, authority, ix, pid) s1 hparse
    rw [hEq]
    exact memEqOutside_refl s.mem R
  exact memEqOutside_trans (hf quota authority ix pid hq s1 a s' hf') hpure

private theorem writesWithin_entrypoint (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (fun x => inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 x) (entrypoint input) := by
  unfold entrypoint
  refine WritesWithin.bind ?_ ?_
  · exact WritesWithin.of_pureM_any _ (PureM.numAccounts input)
  · intro count
    refine WritesWithin.bind ?_ ?_
    · exact WritesWithin.require _ (count == 2) Err.invalidArgument
    · intro _
      exact WritesWithin.bind_parse2_match (R := fun x => inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 x) input
        (fun quota authority ix pid => postQuota quota authority ix pid)
        (by
          intro quota authority ix pid hq
          have hfit' : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 := by rw [hq]; exact fits
          have hR : (fun x => inSpan (AccountView.dataPtr quota) 72 x) =
              (fun x => inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 x) := by rw [hq]
          rw [← hR]
          exact writesWithin_postQuota quota authority ix pid hfit')

/-- `if` distributes over application. -/
private theorem if_apply {α β : Type} (c : Bool) (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by
  cases c <;> rfl

/-- `reserveQuota` stepping stone: version check, key check, then the arithmetic reserve and two writes. -/
private theorem reserveQuota_eq_step (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) :
    reserveQuota quota authority sequence amount state =
      if state.readU64 (AccountView.dataPtr quota) ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (AccountView.dataPtr quota + authorityOffset) ≠
            readPubkey state (AccountView.keyPtr authority) then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (AccountView.dataPtr quota + budgetOffset))
                (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
                (state.readU64 (AccountView.dataPtr quota + reservedOffset))
                (state.readU64 (AccountView.dataPtr quota + sequenceOffset)) sequence amount state with
        | .ok a s' => .ok () ((s'.writeU64 (AccountView.dataPtr quota + reservedOffset) a.fst).writeU64 (AccountView.dataPtr quota + sequenceOffset) a.snd)
        | .err c s' => .err c s' := by
  by_cases h1 : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases h2 : readPubkey state (quota + ABI.accDataOffset + 8) =
        readPubkey state (AccountView.keyPtr authority)
    · have keyCheck := (pubkeyEq_ok_iff (quota + ABI.accDataOffset + 8) (AccountView.keyPtr authority)
        (decide (readPubkey state (quota + ABI.accDataOffset + 8) =
                  readPubkey state (AccountView.keyPtr authority))) state state).mpr ⟨rfl, rfl⟩
      simp [reserveQuota, requireKeyEq, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
        rawStoreU64, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail, Bind.bind, Pure.pure,
        AccountView.dataPtr, budgetOffset, perRequestOffset, reservedOffset, sequenceOffset, authorityOffset,
        h1, h2, keyCheck, if_apply, ← UInt64.add_assoc]
      cases hres : reserve (state.readU64 (quota + ABI.accDataOffset + 40))
        (state.readU64 (quota + ABI.accDataOffset + 48))
        (state.readU64 (quota + ABI.accDataOffset + 56))
        (state.readU64 (quota + ABI.accDataOffset + 64)) sequence amount state <;> simp [hres]
    · have keyCheck := (pubkeyEq_ok_iff (quota + ABI.accDataOffset + 8) (AccountView.keyPtr authority)
        (decide (readPubkey state (quota + ABI.accDataOffset + 8) =
                  readPubkey state (AccountView.keyPtr authority))) state state).mpr ⟨rfl, rfl⟩
      simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, SolanaM.bind, SolanaM.pure,
        SolanaM.require, SolanaM.fail, Bind.bind, Pure.pure, AccountView.dataPtr, h1, h2, keyCheck, if_apply]
  · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, SolanaM.bind, SolanaM.pure,
      SolanaM.require, SolanaM.fail, Bind.bind, Pure.pure, AccountView.dataPtr, h1, if_apply]

/-- If `reserveQuota` runs to a successful exit, the stored authority pubkey equals the caller's key pointer. -/
private theorem reserveQuota_keyOf_success (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState)
    (h : (reserveQuota quota authority sequence amount).runEntry state = (0, result)) :
    readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
  unfold SolanaM.runEntry at h
  rw [reserveQuota_eq_step quota authority sequence amount state] at h
  simp only [AccountView.dataPtr, authorityOffset] at h
  change readPubkey state (quota + ABI.accDataOffset + 8) =
    readPubkey state (AccountView.keyPtr authority)
  by_cases hv : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases hk : readPubkey state (quota + ABI.accDataOffset + 8) =
        readPubkey state (AccountView.keyPtr authority)
    · exact hk
    · simp [hv, hk] at h
      exfalso
      exact (by decide : Err.incorrectProgramId ≠ 0) h.1
  · simp [hv] at h
    exfalso
    exact (by decide : Err.uninitializedAccount ≠ 0) h.1

/-- `requireKeyEq` stepping stone: compare pubkeys, succeed silently or fail with `err`. -/
private theorem requireKeyEq_eq (p1 p2 : Ptr) (err : UInt64) (state : SvmState) :
    requireKeyEq p1 p2 err state =
      (match pubkeyEq p1 p2 state with
       | .ok eq s => (if eq = true then SolanaM.pure () else SolanaM.fail err) s
       | .err c s => .err c s) := by
  unfold requireKeyEq
  simp only [SolanaM.bind, SolanaM.require, Bind.bind]
  cases h : pubkeyEq p1 p2 state <;> simp [h]

/-- `pubkeyEq` never fails. -/
private theorem pubkeyEq_ne_err (p1 p2 : Ptr) (state : SvmState) (c : UInt64) (s : SvmState) :
    pubkeyEq p1 p2 state ≠ .err c s := by
  intro h
  have h' : pubkeyEq p1 p2 state =
      .ok (decide (readPubkey state p1 = readPubkey state p2)) state :=
    (pubkeyEq_ok_iff p1 p2 (decide (readPubkey state p1 = readPubkey state p2)) state state).mpr ⟨rfl, rfl⟩
  rw [h'] at h
  cases h

/-- Skipping zero accounts is the identity. -/
private theorem skipAccounts_zero (cursor : Ptr) (s : SvmState) :
    Input.skipAccounts cursor 0 s = .ok cursor s := by
  simp [Input.skipAccounts]

/-- Reconstruct `parse2` from the two `nextCursor` steps and the account count. -/
private theorem parse2_reconstruct (input : Ptr) (state : SvmState) (authority after : Ptr)
    (hsecond : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (hafter : AccountView.nextCursor authority state = .ok after state)
    (hcount : state.readU64 input = 2) :
    Input.parse2 input state =
      .ok (Input.firstAccount input, authority,
        { ptr := after + 8, len := state.readU64 after },
        after + 8 + state.readU64 after) state := by
  have htwo : (2 : UInt64) - 2 = 0 := by decide
  unfold Input.parse2
  simp only [Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, Pure.pure]
  rw [hcount]
  have hge : decide ((2 : UInt64) ≥ 2) = true := by decide
  simp only [ite_eq_left hge, SolanaM.pure]
  rw [hsecond]
  simp only []
  rw [hafter]
  rw [htwo]
  simp only [skipAccounts_zero]

/-- An error with a nonzero code is not the zero error. -/
private theorem err_code_ne_zero {α : Type} {C : UInt64} (hC : C ≠ 0) {s s' : SvmState}
    (h : (SvmStep.err (α := α) C s) = (SvmStep.err (α := α) 0 s')) : False := by
  injection h with hc hs
  exact hC hc

/-- `pubkeyCopy` never fails with the zero code. -/
private theorem pubkeyCopy_ne_err_zero (dst src : Ptr) (s s' : SvmState) :
    LeanSVM.pubkeyCopy dst src s ≠ .err 0 s' := by
  intro h
  simp only [LeanSVM.pubkeyCopy, SolanaM.pure, SolanaM.require, rawLoadU64, rawStoreU64] at h
  cases h

/-- The `reserve` arithmetic step never returns a nonzero-code error with a zero code. -/
private theorem reserveError (budget cap reserved expected sequence amount code : UInt64)
    (state next : SvmState) (failed : reserve budget cap reserved expected sequence amount state = .err code next) :
    code ≠ 0 ∧ next = state := by
  unfold reserve at failed
  split at failed
  · cases failed; exact ⟨by decide, rfl⟩
  · split at failed
    · cases failed; exact ⟨by decide, rfl⟩
    · split at failed
      · cases failed; exact ⟨by decide, rfl⟩
      · split at failed
        · cases failed; exact ⟨by decide, rfl⟩
        · cases failed

/-- Flattened reduction of `initializeQuota` to an explicit if/else over the pubkey copy. -/
private theorem initializeQuota_eq_step (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    initializeQuota quota authority budget perRequest state =
      if state.readU8 (quota + ABI.accIsSignerOffset) = 0 then .err Err.missingRequiredSignature state
      else if state.readU64 base ≠ 0 then .err Err.accountAlreadyInitialized state
      else if perRequest != 0 && perRequest <= budget then
        match pubkeyCopy (base + authorityOffset) (AccountView.keyPtr authority) state with
        | .ok _ copied =>
          let limits := (copied.writeU64 (base + budgetOffset) budget).writeU64 (base + perRequestOffset) perRequest
          let counters := (limits.writeU64 (base + reservedOffset) 0).writeU64 (base + sequenceOffset) 1
          .ok () (counters.writeU64 (base + 0) 1)
        | .err code next => .err code next
      else .err Err.invalidArgument state := by
  simp only [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
    AccountView.writeDataU64, AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64, Bind.bind, Pure.pure,
    SolanaM.bind, SolanaM.require, SolanaM.pure, UInt64.add_assoc, UInt64.add_zero]
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [unsigned, SolanaM.fail]
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [unsigned, fresh, valid, SolanaM.pure]
      cases pubkeyCopy (quota + (ABI.accDataOffset + authorityOffset)) (AccountView.keyPtr authority) state <;> rfl
    · simp [unsigned, fresh, valid, SolanaM.pure, SolanaM.fail]
  · simp [unsigned, fresh, SolanaM.pure, SolanaM.fail]

/-- `initializeQuota` never fails with the zero code. -/
private theorem initializeQuota_ne_err_zero (quota authority : AccountView) (budget perRequest : UInt64)
    (s s' : SvmState) : initializeQuota quota authority budget perRequest s ≠ .err 0 s' := by
  intro h
  rw [initializeQuota_eq_step] at h
  split at h
  · injection h with hc; exact (by decide : Err.missingRequiredSignature ≠ 0) hc
  · split at h
    · injection h with hc; exact (by decide : Err.accountAlreadyInitialized ≠ 0) hc
    · split at h
      · revert h
        cases hpub : pubkeyCopy (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority) s with
        | ok a c => intro h; cases h
        | err code2 next2 =>
          intro h
          injection h with hc hs
          have hnz : code2 ≠ 0 := by
            intro hz
            exact pubkeyCopy_ne_err_zero _ _ _ _ (by rw [hpub, hz])
          exact hnz hc
      · injection h with hc; exact (by decide : Err.invalidArgument ≠ 0) hc

/-- `reserveQuota` never fails with the zero code. -/
private theorem reserveQuota_ne_err_zero (quota authority : AccountView) (sequence amount : UInt64)
    (s s' : SvmState) : reserveQuota quota authority sequence amount s ≠ .err 0 s' := by
  intro h
  rw [reserveQuota_eq_step quota authority sequence amount s] at h
  split at h
  · injection h with hc; exact (by decide : Err.uninitializedAccount ≠ 0) hc
  · split at h
    · injection h with hc; exact (by decide : Err.incorrectProgramId ≠ 0) hc
    · revert h
      cases hres : reserve (s.readU64 (AccountView.dataPtr quota + budgetOffset))
          (s.readU64 (AccountView.dataPtr quota + perRequestOffset))
          (s.readU64 (AccountView.dataPtr quota + reservedOffset))
          (s.readU64 (AccountView.dataPtr quota + sequenceOffset)) sequence amount s with
      | ok a c => intro h; cases h
      | err code2 next2 =>
        intro h
        injection h with hc hs
        have hnz := reserveError _ _ _ _ _ _ code2 s next2 (by rw [hres])
        exact hnz.1 hc
private theorem pure_bind_step {α β : Type} (a : α) (st : SvmState) (body : α → SvmState → SvmStep β) :
    (match SolanaM.pure a st with
      | .ok a' s' => body a' s'
      | .err c _ => .err c st) = body a st := by
  simp [SolanaM.pure]
def NoZero {α : Type} (m : SolanaM α) : Prop := ∀ s s', m s ≠ .err 0 s'

namespace NoZero
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZero m) (hf : ∀ a, NoZero (f a)) : NoZero (m >>= f) := by
  intro s s' h
  change SolanaM.bind m f s = .err 0 s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c s1 => rw [hm_eq] at h; injection h with hc hs; exact hm s s1 (by rw [hm_eq, hc])
  | ok a s1 => rw [hm_eq] at h; exact hf a s1 s' h
theorem bind_of_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {c : UInt64} (hm : m s = .err c s') (hc : c ≠ 0) :
    (m >>= f) s ≠ .err 0 s' := by
  intro h
  change SolanaM.bind m f s = .err 0 s' at h
  unfold SolanaM.bind at h
  rw [hm] at h
  injection h with hc' hs'
  exact hc hc'
theorem pure (a : α) : NoZero (SolanaM.pure a : SolanaM α) := by
  intro s s' h; simp [SolanaM.pure] at h
theorem fail (code : UInt64) (h : code ≠ 0) : NoZero (SolanaM.fail code : SolanaM Unit) := by
  intro s s' heq; simp [SolanaM.fail] at heq; exact h heq.1
theorem require (b : Bool) (code : UInt64) (h : code ≠ 0) :
    NoZero (SolanaM.require b code : SolanaM Unit) := by
  intro s s' heq
  unfold SolanaM.require at heq
  by_cases hb : b
  · simp [SolanaM.pure, hb] at heq
  · simp [SolanaM.fail, hb] at heq; exact h heq.1
theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → NoZero t) (he : b = false → NoZero e) : NoZero (if b then t else e) := by
  intro s s' heq
  by_cases hb : b = true
  · simp [hb] at heq; exact ht hb s s' heq
  · have hf : b = false := by cases b <;> simp_all
    simp [hf] at heq; exact he hf s s' heq
theorem bind_require {α : Type} {m : SolanaM α} {f : α → Bool}
    (hm : NoZero m) (code : UInt64) (hcode : code ≠ 0) :
    NoZero (m >>= fun x => SolanaM.require (f x) code) :=
  bind hm (fun x => require (f x) code hcode)
end NoZero

theorem noZero_rawLoadU8 (p : Ptr) : NoZero (rawLoadU8 p) := by
  intro s s' h; simp [rawLoadU8] at h
theorem noZero_rawLoadU64 (p : Ptr) : NoZero (rawLoadU64 p) := by
  intro s s' h; simp [rawLoadU64] at h

theorem noZero_nextCursor (acc : AccountView) : NoZero (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine NoZero.bind (noZero_rawLoadU8 acc) ?_
  intro dup
  refine NoZero.cond (dup == ABI.nonDupMarker) ?_ ?_
  · intro ht
    refine NoZero.bind (noZero_rawLoadU64 (acc + ABI.accDataLenOffset)) ?_
    intro dlen
    exact NoZero.pure _
  · intro hf
    exact NoZero.pure _

theorem skip_dec (r : UInt64) (hr : r ≠ 0) : (r - 1).toNat = r.toNat - 1 := by
  rw [UInt64.toNat_sub]
  have hone : UInt64.toNat 1 = 1 := by decide
  have hn : r.toNat < 2 ^ 64 := UInt64.toNat_lt r
  have hpos : 0 < r.toNat := by
    have hn0 : r.toNat ≠ 0 := by
      intro hz
      apply hr
      exact (UInt64.toNat_inj).mp (by rw [hz]; rfl)
    omega
  have hsplit : 2 ^ 64 - UInt64.toNat 1 + r.toNat = 2 ^ 64 + (r.toNat - 1) := by omega
  rw [hsplit, Nat.add_mod, Nat.mod_self]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem noZero_skipAccounts (cursor : Ptr) (remaining : UInt64) :
    NoZero (Input.skipAccounts cursor remaining) := by
  refine Nat.strongRecOn (motive := fun n => ∀ (acc : Ptr) (r : UInt64), r.toNat = n → NoZero (Input.skipAccounts acc r))
    remaining.toNat (fun n ih acc r hr => ?_) cursor remaining rfl
  by_cases h0 : r = 0
  · simp [Input.skipAccounts, h0]
    exact NoZero.pure _
  · have hstep0 : Input.skipAccounts acc r =
        (if h : r = 0 then pure acc else
          AccountView.nextCursor acc >>= fun next => Input.skipAccounts next (r - 1)) := by
      rw [Input.skipAccounts.eq_1]
    have hstep : Input.skipAccounts acc r =
        AccountView.nextCursor acc >>= fun next => Input.skipAccounts next (r - 1) := by
      rw [hstep0, dif_neg h0]
    rw [hstep]
    exact NoZero.bind (noZero_nextCursor acc)
      (fun next => ih (r - 1).toNat (by
        rw [skip_dec r h0, hr]
        have hrnat : 0 < r.toNat := Nat.pos_of_ne_zero (by
          intro hz
          apply h0
          exact (UInt64.toNat_inj).mp (by rw [hz]; rfl))
        omega) next (r - 1) rfl)

theorem noZero_isWritable (acc : AccountView) : NoZero (AccountView.isWritable acc) := by
  unfold AccountView.isWritable
  refine NoZero.bind (noZero_rawLoadU8 _) ?_
  intro b
  exact NoZero.pure _

theorem noZero_isSigner (acc : AccountView) : NoZero (AccountView.isSigner acc) := by
  unfold AccountView.isSigner
  refine NoZero.bind (noZero_rawLoadU8 _) ?_
  intro b
  exact NoZero.pure _

theorem noZero_pubkeyEq (p1 p2 : Ptr) : NoZero (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine NoZero.bind (noZero_rawLoadU64 p1) ?_
  intro a0
  refine NoZero.bind (noZero_rawLoadU64 p2) ?_
  intro b0
  refine NoZero.cond (a0 != b0) ?_ ?_
  · intro ht; exact NoZero.pure false
  · intro hf
    refine NoZero.bind (noZero_rawLoadU64 (p1 + 8)) ?_
    intro a1
    refine NoZero.bind (noZero_rawLoadU64 (p2 + 8)) ?_
    intro b1
    refine NoZero.cond (a1 != b1) ?_ ?_
    · intro ht; exact NoZero.pure false
    · intro hf1
      refine NoZero.bind (noZero_rawLoadU64 (p1 + 16)) ?_
      intro a2
      refine NoZero.bind (noZero_rawLoadU64 (p2 + 16)) ?_
      intro b2
      refine NoZero.cond (a2 != b2) ?_ ?_
      · intro ht; exact NoZero.pure false
      · intro hf2
        refine NoZero.bind (noZero_rawLoadU64 (p1 + 24)) ?_
        intro a3
        refine NoZero.bind (noZero_rawLoadU64 (p2 + 24)) ?_
        intro b3
        exact NoZero.pure (a3 == b3)

theorem noZero_parse2 (input : Ptr) : NoZero (Input.parse2 input) := by
  unfold Input.parse2
  refine NoZero.bind ?_ ?_
  · exact noZero_rawLoadU64 input
  · intro n
    refine NoZero.bind (NoZero.require (decide (n >= 2)) Err.notEnoughAccountKeys (by decide)) ?_
    intro _
    refine NoZero.bind (noZero_nextCursor (Input.firstAccount input)) ?_
    intro acc1
    refine NoZero.bind (noZero_nextCursor acc1) ?_
    intro after1
    refine NoZero.bind (noZero_skipAccounts after1 (n - 2)) ?_
    intro after
    refine NoZero.bind (noZero_rawLoadU64 after) ?_
    intro ixLen
    exact NoZero.pure _

theorem noZero_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NoZero (initializeQuota quota authority budget perRequest) :=
  initializeQuota_ne_err_zero quota authority budget perRequest

theorem noZero_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZero (reserveQuota quota authority sequence amount) :=
  reserveQuota_ne_err_zero quota authority sequence amount

theorem noZero_entrypoint (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    NoZero (entrypoint input) := by
  unfold entrypoint
  refine NoZero.bind ?_ ?_
  · exact noZero_rawLoadU64 input
  · intro count
    refine NoZero.bind (NoZero.require (decide (count == 2)) Err.invalidArgument (by decide)) ?_
    intro _
    refine NoZero.bind ?_ ?_
    · exact noZero_parse2 input
    · intro t
      rcases t with ⟨quota, authority, ix, programId⟩
      refine NoZero.bind (NoZero.require (decide (ix.len == 24)) Err.invalidInstructionData (by decide)) ?_
      intro _
      refine NoZero.bind (NoZero.bind (noZero_rawLoadU8 quota) (fun dup => NoZero.require (dup == ABI.nonDupMarker) Err.invalidAccountData (by decide))) ?_
      intro _
      refine NoZero.bind (NoZero.bind (noZero_rawLoadU8 authority) (fun dup => NoZero.require (dup == ABI.nonDupMarker) Err.invalidAccountData (by decide))) ?_
      intro _
      refine NoZero.bind (NoZero.bind_require (noZero_isWritable quota) Err.invalidAccountData (by decide)) ?_
      intro _
      refine NoZero.bind (NoZero.bind_require (noZero_isSigner authority) Err.missingRequiredSignature (by decide)) ?_
      intro _
      refine NoZero.bind (NoZero.bind_require (noZero_pubkeyEq (AccountView.ownerPtr quota) programId) Err.illegalOwner (by decide)) ?_
      intro _
      refine NoZero.bind (noZero_rawLoadU64 (quota + ABI.accDataLenOffset)) ?_
      intro size
      refine NoZero.bind (NoZero.require (decide (size == quotaSize)) Err.invalidAccountData (by decide)) ?_
      intro _
      refine NoZero.bind (noZero_rawLoadU64 (ix.ptr + 0)) ?_
      intro operation
      refine NoZero.bind (noZero_rawLoadU64 (ix.ptr + 8)) ?_
      intro first
      refine NoZero.bind (noZero_rawLoadU64 (ix.ptr + 16)) ?_
      intro second
      refine NoZero.cond (decide (operation == 1)) ?_ ?_
      · intro ht
        exact noZero_initializeQuota quota authority first second
      · intro hf
        refine NoZero.cond (decide (operation == 2)) ?_ ?_
        · intro ht
          exact noZero_reserveQuota quota authority first second
        · intro hf2
          exact NoZero.fail Err.invalidInstructionData (by decide)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data
    (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hout : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    intro hspan
    have h1 : (AccountView.dataPtr (Input.firstAccount input)).toNat ≤ addr.toNat := hspan.1
    have h2 : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 := hspan.2
    rcases outside with hlt | hge
    · omega
    · omega
  have hnz : NoZero (entrypoint input) := noZero_entrypoint input fits
  cases h : entrypoint input state with
  | ok a s' =>
      simp only [SolanaM.runEntry, h] at accepted
      have hs' : s' = result := by injection accepted with _ hs'
      have hok : entrypoint input state = .ok () s' := by rw [h]
      have hres0 := WritesWithin.readU8_outside (writesWithin_entrypoint input fits) hok hout
      rw [hs'] at hres0
      exact hres0
  | err c s' =>
      simp only [SolanaM.runEntry, h] at accepted
      have hc : c = 0 := by injection accepted with hc _
      have hs' : s' = result := by injection accepted with _ hs'
      subst s'
      subst c
      exact False.elim (hnz state result (by rw [h]))
