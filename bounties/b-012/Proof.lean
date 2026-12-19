import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr) (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have cond_apply {α β : Type} (c : Bool) (f g : α → β) (x : α) :
      (if c then f else g) x = if c then f x else g x := by
    cases c <;> rfl

  have reserveQuota_step (quota authority : AccountView) (sequence amount : UInt64)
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
          h1, h2, keyCheck, cond_apply, ← UInt64.add_assoc]
        cases hres : reserve (state.readU64 (quota + ABI.accDataOffset + 40))
          (state.readU64 (quota + ABI.accDataOffset + 48))
          (state.readU64 (quota + ABI.accDataOffset + 56))
          (state.readU64 (quota + ABI.accDataOffset + 64)) sequence amount state <;> simp [hres]
      · have keyCheck := (pubkeyEq_ok_iff (quota + ABI.accDataOffset + 8) (AccountView.keyPtr authority)
          (decide (readPubkey state (quota + ABI.accDataOffset + 8) =
                    readPubkey state (AccountView.keyPtr authority))) state state).mpr ⟨rfl, rfl⟩
        simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, SolanaM.bind, SolanaM.pure,
          SolanaM.require, SolanaM.fail, Bind.bind, Pure.pure, AccountView.dataPtr, h1, h2, keyCheck, cond_apply]
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, SolanaM.bind, SolanaM.pure,
        SolanaM.require, SolanaM.fail, Bind.bind, Pure.pure, AccountView.dataPtr, h1, cond_apply]

  have reserveQuota_keyEq (quota authority : AccountView) (sequence amount : UInt64)
      (state result : SvmState)
      (h : (reserveQuota quota authority sequence amount).runEntry state = (0, result)) :
      readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
    rw [SolanaM.runEntry] at h
    rw [reserveQuota_step quota authority sequence amount state] at h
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

  have skipAccounts_zero (cursor : Ptr) (s : SvmState) :
      Input.skipAccounts cursor 0 s = .ok cursor s := by
    simp [Input.skipAccounts]

  have parse2_eq (input : Ptr) (state : SvmState) (authority after : Ptr)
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

  have requireKeyEq_step (p1 p2 : Ptr) (err : UInt64) (state : SvmState) :
      requireKeyEq p1 p2 err state =
        (match pubkeyEq p1 p2 state with
         | .ok eq s => (if eq = true then SolanaM.pure () else SolanaM.fail err) s
         | .err c s => .err c s) := by
    unfold requireKeyEq
    simp only [SolanaM.bind, SolanaM.require, Bind.bind]
    cases h : pubkeyEq p1 p2 state <;> simp [h]

  have pubkeyEq_err_false (p1 p2 : Ptr) (state : SvmState) (c : UInt64) (s : SvmState) :
      pubkeyEq p1 p2 state ≠ .err c s := by
    intro h
    have h' : pubkeyEq p1 p2 state =
        .ok (decide (readPubkey state p1 = readPubkey state p2)) state :=
      (pubkeyEq_ok_iff p1 p2 (decide (readPubkey state p1 = readPubkey state p2)) state state).mpr ⟨rfl, rfl⟩
    rw [h'] at h
    cases h
  unfold entrypoint SolanaM.runEntry at accepted
  simp only [SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure, Bind.bind,
    Input.numAccounts, rawLoadU64, AccountView.nextCursor, AccountView.isSigner, AccountView.isWritable,
    AccountView.dataLen, loadU64, AccountView.dataPtr] at accepted
  by_cases hcount : state.readU64 input = 2
  · simp [hcount, SolanaM.pure, SolanaM.fail] at accepted
    let after := if state.mem authority = ABI.nonDupMarker then
        authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
      else authority + 8
    have hafter : AccountView.nextCursor authority state = .ok after state := by
      rw [AccountView.nextCursor_exact]
    have hparse := parse2_eq input state authority after second hafter hcount
    rw [hparse] at accepted
    by_cases hlen : state.readU64 after = 24
    · simp [hlen] at accepted
      by_cases hdupq : state.readU8 (Input.firstAccount input) == ABI.nonDupMarker
      · simp [AccountView.requireNonDup, rawLoadU8, SolanaM.bind, SolanaM.require, SolanaM.pure,
          SolanaM.fail, Bind.bind, Pure.pure, hdupq] at accepted
        by_cases hdupb : state.readU8 authority = ABI.nonDupMarker
        · simp [AccountView.requireNonDup, rawLoadU8, SolanaM.bind, SolanaM.require, SolanaM.pure,
            SolanaM.fail, Bind.bind, Pure.pure, hdupb] at accepted
          by_cases hwq : state.readU8 (Input.firstAccount input + 2) != 0
          · simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, SolanaM.bind,
              SolanaM.require, SolanaM.pure, SolanaM.fail, Bind.bind, Pure.pure, hwq] at accepted
            by_cases hsig : state.readU8 (authority + ABI.accIsSignerOffset) != 0
            · simp [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, SolanaM.bind,
                SolanaM.require, SolanaM.pure, SolanaM.fail, Bind.bind, Pure.pure, hsig] at accepted
              have hsigP : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by simpa using hsig
              simp only [requireKeyEq_step] at accepted
              have hpkok : pubkeyEq (Input.firstAccount input).ownerPtr (after + 8 + 24) state =
                  .ok (decide (readPubkey state (Input.firstAccount input).ownerPtr =
                    readPubkey state (after + 8 + 24))) state :=
                (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩
              simp [hpkok] at accepted
              by_cases keyEq : readPubkey state (Input.firstAccount input).ownerPtr =
                  readPubkey state (after + 8 + 24)
              · rw [if_pos keyEq] at accepted
                simp only [SolanaM.pure] at accepted
                by_cases hsize : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
                · rw [if_pos hsize] at accepted
                  simp only [SolanaM.pure] at accepted
                  by_cases hop1 : state.readU64 (after + 8) = 1
                  · rw [if_pos hop1] at accepted
                    change SolanaM.runEntry (initializeQuota (Input.firstAccount input) authority
                      (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))) state = (0, result) at accepted
                    have hrej := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
                      (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state
                      (by simp [initialized])
                    rcases hrej with ⟨hcode, _⟩
                    have hcode0 : (SolanaM.runEntry (initializeQuota (Input.firstAccount input) authority
                        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))) state).1 = 0 := by
                      rw [accepted]
                    exact False.elim (hcode hcode0)
                  · rw [if_neg hop1] at accepted
                    by_cases hop2 : state.readU64 (after + 8) = 2
                    · rw [if_pos hop2] at accepted
                      change SolanaM.runEntry (reserveQuota (Input.firstAccount input) authority
                        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))) state = (0, result) at accepted
                      exact ⟨hsigP, reserveQuota_keyEq (Input.firstAccount input) authority
                        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state result accepted⟩
                    · exfalso
                      simp [hop2] at accepted
                      change (Err.invalidInstructionData, state) = (0, result) at accepted
                      exact (by decide : Err.invalidInstructionData ≠ 0) (congrArg Prod.fst accepted)
                · exfalso
                  simp [hsize] at accepted
                  change (Err.invalidAccountData, state) = (0, result) at accepted
                  exact (by decide : Err.invalidAccountData ≠ 0) (congrArg Prod.fst accepted)
              · exfalso
                simp [keyEq] at accepted
                change (Err.illegalOwner, state) = (0, result) at accepted
                exact (by decide : Err.illegalOwner ≠ 0) (congrArg Prod.fst accepted)
            · exfalso
              have hfalse : (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = false := by
                simpa using hsig
              simp [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, SolanaM.bind,
                SolanaM.require, SolanaM.pure, SolanaM.fail, Bind.bind, Pure.pure, hfalse] at accepted
              exact (by decide : Err.missingRequiredSignature ≠ 0) accepted.1
          · exfalso
            have hfalse : (state.readU8 (Input.firstAccount input + 2) != 0) = false := by
              simpa using hwq
            simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, SolanaM.bind,
              SolanaM.require, SolanaM.pure, SolanaM.fail, Bind.bind, Pure.pure, hfalse] at accepted
            exact (by decide : Err.invalidAccountData ≠ 0) accepted.1
        · exfalso
          simp [hdupb] at accepted
          change (Err.invalidAccountData, state) = (0, result) at accepted
          exact (by decide : Err.invalidAccountData ≠ 0) (congrArg Prod.fst accepted)
      · exfalso
        have hfalse : (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = false := by
          simpa using hdupq
        simp [AccountView.requireNonDup, rawLoadU8, SolanaM.bind, SolanaM.require, SolanaM.pure,
          SolanaM.fail, Bind.bind, Pure.pure, hfalse] at accepted
        exact (by decide : Err.invalidAccountData ≠ 0) accepted.1
    · exfalso
      simp [hlen] at accepted
      change (Err.invalidInstructionData, state) = (0, result) at accepted
      exact (by decide : Err.invalidInstructionData ≠ 0) (congrArg Prod.fst accepted)
  · exfalso
    simp [hcount] at accepted
    change (Err.invalidArgument, state) = (0, result) at accepted
    exact (by decide : Err.invalidArgument ≠ 0) (congrArg Prod.fst accepted)
