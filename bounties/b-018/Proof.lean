import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

namespace Bounty018

/-- Invariant carried by every proposal reached by a run of approve/reject votes: the approval and rejection
    lists are duplicate-free and disjoint, every approver holds the vote permission, and an approved proposal
    has at least `threshold` approvals. -/
abbrev VoteInvariant (ms : Multisig) (p : Proposal) : Prop :=
  p.approved.Nodup ∧ p.rejected.Nodup ∧
  (∀ k, k ∈ p.approved → k ∉ p.rejected) ∧
  (∀ k, k ∈ p.approved → ms.memberHasPermission k .vote = true) ∧
  (∀ ts, p.status = .approved ts → ms.threshold ≤ p.approved.length)

/-- A successful approve sets the approval list to `insertKeySorted` of the old one. -/
theorem approve_fields (ms : Multisig) {p p' : Proposal} (k : Pubkey) (now : Int)
    (h : proposalApprove ms p k now = .ok p') :
    p'.approved = insertKeySorted k p.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

/-- A successful reject sets the approval list to `removeKey` of the old one. -/
theorem reject_fields (ms : Multisig) {p p' : Proposal} (k : Pubkey) (now : Int)
    (h : proposalReject ms p k now = .ok p') :
    p'.approved = removeKey k p.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

/-- A rejection can never leave the proposal approved. -/
theorem reject_status_ne_approved (ms : Multisig) {p p' : Proposal} (k : Pubkey) (now ts : Int)
    (h : proposalReject ms p k now = .ok p') : p'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts0 =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      by_cases hc : (insertKeySorted k p.rejected).length ≥ ms.cutoff
      · simp [hc]
      · simp [hc]
  | _ => rw [hst] at h; cases h

/-- One successful approve inserts the voter and preserves every earlier approval's vote permission. -/
theorem approve_step (ms : Multisig) (p p' : Proposal) (k : Pubkey) (now : Int)
    (h : VoteInvariant ms p)
    (happ : proposalApprove ms p k now = .ok p') : VoteInvariant ms p' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := h
  obtain ⟨hmemk, hpermk⟩ := proposalApprove_requires_vote ms p p' k now happ
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalApprove_preserves_disjoint_and_nodup ms p p' k now hndA hndR hdisj happ
  have hquo : ∀ ts, p'.status = .approved ts → ms.threshold ≤ p'.approved.length := by
    intro ts hst
    exact proposalApprove_approved_implies_threshold ms p p' k now ts happ hst
  have hfields := approve_fields ms k now happ
  constructor
  · exact hndA'
  · constructor
    · exact hndR'
    · constructor
      · exact hdisj'
      · constructor
        · intro k' hk'
          rw [hfields, mem_insertKeySorted] at hk'
          rcases hk' with rfl | hkin
          · exact hpermk
          · exact hperm k' hkin
        · exact hquo

/-- One successful reject removes the voter from the approval list; the remaining approvals keep their vote
    permission, and a rejection can never leave the proposal approved. -/
theorem reject_step (ms : Multisig) (p p' : Proposal) (k : Pubkey) (now : Int)
    (h : VoteInvariant ms p)
    (hrej : proposalReject ms p k now = .ok p') : VoteInvariant ms p' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := h
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalReject_preserves_disjoint_and_nodup ms p p' k now hndA hndR hdisj hrej
  have hfields := reject_fields ms k now hrej
  have hne : ∀ ts, p'.status ≠ .approved ts := by
    intro ts
    exact reject_status_ne_approved ms k now ts hrej
  constructor
  · exact hndA'
  · constructor
    · exact hndR'
    · constructor
      · exact hdisj'
      · constructor
        · intro k' hk'
          rw [hfields] at hk'
          exact hperm k' (mem_removeKey_imp k k' p.approved hk')
        · intro ts' hst''
          exact False.elim (hne ts' hst'')

/-- The per-vote step: approve when the vote flag is set, reject otherwise. -/
def voteStep (ms : Multisig) (q : Proposal) (v : Bool × Pubkey × Int) : Except MultisigError Proposal :=
  if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2

/-- Folding the vote step preserves the invariant. -/
theorem voteStep_fold (ms : Multisig) : ∀ (votes : List (Bool × Pubkey × Int)) (p0 : Proposal),
    VoteInvariant ms p0 → ∀ (p : Proposal), votes.foldlM (voteStep ms) p0 = .ok p → VoteInvariant ms p
  | [], p0, h0, p, h => by
      rw [List.foldlM_nil] at h
      cases h
      exact h0
  | v :: vs, p0, h0, p, h => by
      rw [List.foldlM_cons] at h
      cases hv : voteStep ms p0 v with
      | error e =>
          simp [hv] at h
          cases h
      |          ok s =>
          simp [hv] at h
          have hstep : VoteInvariant ms s := by
            rcases v with ⟨b, k, ts⟩
            simp only [voteStep] at hv
            split at hv
            · exact approve_step ms p0 s k ts h0 hv
            · exact reject_step ms p0 s k ts h0 hv
          exact voteStep_fold ms vs s hstep p h

/-- Creating a proposal with `draft = false` yields an active proposal with empty vote lists. -/
theorem proposalCreate_active (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    {p : Proposal} (h : proposalCreate ms multisigKey creator txIndex false created = .ok p) :
    p.status = .active created ∧ p.approved = [] ∧ p.rejected = [] ∧ p.cancelled = [] := by
  unfold proposalCreate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  simp

end Bounty018

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hp0 : Bounty018.VoteInvariant ms p0 := by
    obtain ⟨hst, hA, hR, hC⟩ := Bounty018.proposalCreate_active ms multisigKey creator txIndex created hcreate
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hA]; exact List.nodup_nil
    · rw [hR]; exact List.nodup_nil
    · intro k hk; rw [hA] at hk; cases hk
    · intro k hk; rw [hA] at hk; cases hk
    · intro ts hst'
      rw [hst] at hst'
      cases hst'
  have hinv : Bounty018.VoteInvariant ms p := by
    change votes.foldlM (Bounty018.voteStep ms) p0 = .ok p at hrun
    exact Bounty018.voteStep_fold ms votes p0 hp0 p hrun
  obtain ⟨hndA, hndR, hdisj, hperm, hquo⟩ := hinv
  exact ⟨hndA, fun k hk => hperm k hk, hquo ts happ⟩
