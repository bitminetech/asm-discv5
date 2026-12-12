import Proofs.Discv5ShellCloseARM64WindowsPeerEval

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Request Completion)
open Discv5.ShellClose.ARM64.MacOS (Away patch cellsPatch permPatch)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ENREndpoint.ARM64 (read32_same)
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 7500

private theorem withinContains {r : Region} {a : Address} (valid : r.Valid)
    (inside : Within r.base r.size a) : r.Contains a := by
  obtain ⟨i, fit, rfl⟩ := inside
  exact offset_in valid fit

private theorem grantedReadAway {s : State} {targets : ImportTargets} {event : Observation} {a ptr : Address}
    {width : Nat} (peer : PeerByte s a) (entryValid : ∀ r ∈ readRegions s, r.Valid)
    (granted : Granted s targets event) (reads : event.reads = some (ptr, width)) :
    Away ptr a width := by
  obtain ⟨r, member, span⟩ := (granted.2.1 _ _ reads).1
  intro i fit eq
  exact peer.1 r (List.mem_append_right _ member) (eq ▸ withinContains (entryValid r member) (span i fit))

private theorem grantedWriteAway {s : State} {targets : ImportTargets} {event : Observation} {a ptr : Address}
    {width : Nat} (peer : PeerByte s a) (entryValid : ∀ r ∈ allowedWrites s, r.Valid)
    (granted : Granted s targets event) (writes : event.writes = some (ptr, width)) :
    Away ptr a width := by
  obtain ⟨r, member, span⟩ := (granted.2.2 _ _ writes).1
  intro i fit eq
  exact peer.2.1 r member (eq ▸ withinContains (entryValid r member) (span i fit))

private theorem observedRequest (u : State) (i : Instr) : (observe u i).request = none := by
  unfold observe
  split <;> rfl

private theorem observedPC (u : State) (i : Instr) : (observe u i).pc = u.pc := by
  unfold observe
  split <;> rfl

theorem CertifiedReplay.transport {s u v : State} {targets : ImportTargets} {c : Context} {replies : Replies}
    {trace : List Observation} {effects : List (Request × Completion)}
    (path : CertifiedReplay s targets replies u trace effects v)
    (entry : Entry targets c s) (granted : ∀ event ∈ trace, Granted s targets event)
    {a : Address} (peer : PeerByte s a) (byte : BitVec 8) :
    Replay (patch s a byte) targets replies (patch u a byte) trace effects (patch v a byte) := by
  have readable : ∀ r ∈ readRegions s, r.Valid := by
    intro r member
    apply entry.valid
    simp only [readRegions, List.mem_cons] at member
    rcases member with rfl | rfl | imported
    · simp
    · simp
    · exact List.mem_append_left _ (List.mem_append_right _ imported)
  have writable : ∀ r ∈ allowedWrites s, r.Valid := by
    intro r member
    simp only [allowedWrites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact entry.valid _ (by simp)
    · have valid : (context s).base.toNat + 64 ≤ 2^64 := entry.valid (context s) (by simp)
      change (context s).base.toNat + 8 ≤ 2^64
      omega
    · have valid : (context s).base.toNat + 64 ≤ 2^64 := entry.valid (context s) (by simp)
      change ((context s).base + 16).toNat + 8 ≤ _
      rw [BitVec.toNat_add]
      change (((context s).base.toNat + 16) % 2^64) + 8 ≤ 2^64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  induction path with
  | nil => exact .nil _
  | @native u t v trace effects i known live running apart mapped executable fetched retired _ ih =>
    have event := granted _ (List.mem_cons_self)
    have tail := ih (fun obs mem => granted obs (List.mem_cons_of_mem _ mem))
    have execSpan := event.1
    rw [observedRequest] at execSpan
    change (∃ r ∈ codeRegions s, Discv5.ShellSockaddr.ARM64.Span r.base r.size (observe u i).pc 4) ∧ _ at execSpan
    have fetchAway : Away u.pc a 4 := by
      obtain ⟨r, member, span⟩ := execSpan.1
      rw [observedPC] at span
      intro j fit eq
      have valid := entry.valid r (List.mem_append_left _ (List.mem_append_left _ member))
      exact peer.1 r (List.mem_append_left _ member) (eq ▸ withinContains valid (span j fit))
    have fetchedPatched : decode ((patch u a byte).mem.read32 (patch u a byte).pc) = some i := by
      change decode ((patch u a byte).mem.read32 u.pc) = _
      rw [read32_same u.pc (cellsPatch u a u.pc byte 4 fetchAway)]
      exact fetched
    have retiredPatched :=
      evalPeer i known s.pc u a byte
        (fun _ _ h => grantedReadAway peer readable event h)
        (fun _ _ h => grantedWriteAway peer writable event h)
    rw [retired] at retiredPatched
    have sameObs : observe (patch u a byte) i = observe u i := by
      unfold observe
      split <;> rfl
    rw [← sameObs]
    exact .native i live running apart mapped
      ((permPatch u a u.pc byte _ 4).trans executable) fetchedPatched retiredPatched tail
  | close live atAPI _ ih =>
    exact .close live atAPI (ih (fun obs mem => granted obs (List.mem_cons_of_mem _ mem)))
  | cleanup live atAPI _ ih =>
    exact .cleanup live atAPI (ih (fun obs mem => granted obs (List.mem_cons_of_mem _ mem)))

private theorem CertifiedReplay.splitAfter {s u mid final : State} {targets : ImportTargets} {replies : Replies}
    {before trace : List Observation} {leftCalls effects : List (Request × Completion)}
    (targetsDistinct : targets.close ≠ targets.cleanup)
    (first : Replay s targets replies u before leftCalls mid)
    (whole : CertifiedReplay s targets replies u trace effects final)
    (enough : before.length ≤ trace.length) :
    ∃ suffix rightCalls,
      CertifiedReplay s targets replies u before leftCalls mid ∧
      CertifiedReplay s targets replies mid suffix rightCalls final ∧
      trace = before ++ suffix ∧ effects = leftCalls ++ rightCalls := by
  induction first generalizing trace effects final with
  | nil => exact ⟨trace, effects, .nil _, whole, rfl, rfl⟩
  | native i live running apart mapped executable fetched retired _ ih =>
    cases whole with
    | nil => simp at enough
    | native other known _ _ _ _ _ decoded effect remaining =>
      have same := Option.some.inj (fetched.symm.trans decoded)
      subst other
      cases retired
      cases effect
      obtain ⟨tail, calls, cert, suffix, events, requests⟩ := ih remaining (by simpa using enough)
      exact ⟨tail, calls, .native i known live running apart mapped executable fetched rfl cert,
        suffix, congrArg (List.cons _) events, requests⟩
    | close _ atAPI _ => exact False.elim (apart.1 atAPI)
    | cleanup _ atAPI _ => exact False.elim (apart.2 atAPI)
  | close live atAPI _ ih =>
    cases whole with
    | nil => simp at enough
    | native _ _ _ _ apart _ _ _ _ _ => exact False.elim (apart.1 atAPI)
    | close _ _ remaining =>
      obtain ⟨tail, calls, cert, suffix, events, requests⟩ := ih remaining (by simpa using enough)
      exact ⟨tail, calls, .close live atAPI cert, suffix,
        congrArg (List.cons _) events, congrArg (List.cons _) requests⟩
    | cleanup _ other _ => exact False.elim (targetsDistinct (atAPI.symm.trans other))
  | cleanup live atAPI _ ih =>
    cases whole with
    | nil => simp at enough
    | native _ _ _ _ apart _ _ _ _ _ => exact False.elim (apart.2 atAPI)
    | close _ other _ => exact False.elim (targetsDistinct (other.symm.trans atAPI))
    | cleanup _ _ remaining =>
      obtain ⟨tail, calls, cert, suffix, events, requests⟩ := ih remaining (by simpa using enough)
      exact ⟨tail, calls, .cleanup live atAPI cert, suffix,
        congrArg (List.cons _) events, congrArg (List.cons _) requests⟩

theorem peerByteAtPrefix {s mid final : State} {targets : ImportTargets} {c : Context} {replies : Replies}
    {before after : List Observation} {leftCalls rightCalls : List (Request × Completion)}
    (entry : Entry targets c s)
    (first : Replay s targets replies s before leftCalls mid)
    (last : Replay s targets replies mid after rightCalls final)
    (stop : final.pc = continuation s) {a : Address} (peer : PeerByte s a) (byte : BitVec 8) :
    Replay (patch s a byte) targets replies (patch s a byte) before leftCalls (patch mid a byte) ∧
    Replay (patch s a byte) targets replies (patch mid a byte) after rightCalls (patch final a byte) := by
  have whole := first.append last
  have allGranted := grants entry whole stop
  obtain ⟨expected, out, certified, returned, _, _⟩ := execute (replies := replies) entry
  obtain ⟨traceEq, _, rfl⟩ := certified.erase.uniqueAtContinuation entry.distinct returned.pc whole stop
  obtain ⟨_, _, initial, suffix, _, _⟩ := certified.splitAfter entry.distinct.1 first
    (by rw [traceEq, List.length_append]; omega)
  obtain ⟨rfl, rfl, _⟩ := suffix.erase.uniqueAtContinuation entry.distinct stop last stop
  exact ⟨initial.transport entry (fun obs mem => allGranted obs (List.mem_append_left _ mem)) peer byte,
    suffix.transport entry (fun obs mem => allGranted obs (List.mem_append_right _ mem)) peer byte⟩

end Discv5.ShellClose.ARM64.Windows
