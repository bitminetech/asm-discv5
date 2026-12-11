import ImportedProofs.Discv5MessageDecrypt.ARM64.CompleteSchedule
import ImportedProofs.Discv5MessageDecrypt.ARM64.PairOpen

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.AES128CTR.ARM64 (ctrFrameLeaveEvents)
open Crypto.Baseline (CallAccess BorrowScope)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-- The geometry, return site and zero-versus-nonzero status visible to callers. -/
structure PublicInput (s t : State) (a b : ByteList) (h k : Header) : Prop where
  headerPointer : s.readReg64 .x0 = t.readReg64 .x0
  keyPointer : s.readReg64 .x1 = t.readReg64 .x1
  packetPointer : s.readReg64 .x2 = t.readReg64 .x2
  outputPointer : s.readReg64 .x3 = t.readReg64 .x3
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  offset : a.offset = b.offset
  packetCount : a.bytes.size = b.bytes.size
  headerCount : h.associated.size = k.associated.size

theorem PublicInput.sealed {s t a b h k} (sameInput : PublicInput s t a b h k) :
    (sealed a.bytes h).size = (sealed b.bytes k).size := by
  simp only [Discv5.MessageDecrypt.sealed, ByteArray.size_extract, sameInput.packetCount, sameInput.headerCount]

private theorem same_prelude {base copy gcm calls s t a b h k keyA keyB capacity}
    (entryA : Entry base copy gcm calls s a h keyA capacity)
    (entryB : Entry base copy gcm calls t b k keyB capacity) (sameInput : PublicInput s t a b h k) :
    preludeTrace s = preludeTrace t := by
  obtain ⟨_, _, headerA, packetA⟩ := entryA.readCountFields
  obtain ⟨_, _, headerB, packetB⟩ := entryB.readCountFields
  have packet : (startGuard s).readReg64 .x24 = (startGuard t).readReg64 .x24 :=
    BitVec.eq_of_toNat_eq (packetA.trans (sameInput.packetCount.trans packetB.symm))
  have header : (startGuard s).readReg64 .x23 = (startGuard t).readReg64 .x23 :=
    BitVec.eq_of_toNat_eq (headerA.trans (sameInput.headerCount.trans headerB.symm))
  have pc := entryA.pc.trans entryB.pc.symm
  unfold preludeTrace
  rw [guard_events_public (congrArg (· + 60#64) pc) (congrArg (· - 1408#64) sameInput.stack) packet header,
    pc, sameInput.stack, sameInput.headerPointer, sameInput.packetPointer]

private theorem same_prefix {base copy gcm calls s t a b h k keyA keyB capacity}
    (entryA : Entry base copy gcm calls s a h keyA capacity)
    (entryB : Entry base copy gcm calls t b k keyB capacity) (sameInput : PublicInput s t a b h k) :
    beforeOpenTrace base copy gcm s a h = beforeOpenTrace base copy gcm t b k := by
  unfold beforeOpenTrace throughCopyCallTrace payloadSlice copySlice privateStack
  simp only [same_prelude entryA entryB sameInput, sameInput.stack, sameInput.packetPointer, sameInput.offset,
    sameInput.headerCount, sameInput.sealed, Crypto.HMACSHA256.regionSlice, packetBuffer, sealedBuffer,
    privateStack]

private theorem same_raw_status {s t a b h k keyA keyB capacity}
    (sameInput : PublicInput s t a b h k) (left : MatchingDecode a.bytes h) (right : MatchingDecode b.bytes k)
    (enoughA : 17 ≤ (sealed a.bytes h).size) (enoughB : 17 ≤ (sealed b.bytes k).size)
    (success : (openMessage a.bytes h keyA capacity).1 = 0 ↔ (openMessage b.bytes k keyB capacity).1 = 0) :
    (gcmAD keyA h.nonce (sealedList a.bytes h) (associatedList h) capacity).1 =
      (gcmAD keyB k.nonce (sealedList b.bytes k) (associatedList k) capacity).1 := by
  have statuses := call_success_public left right enoughA enoughB success
  have tagA : ¬ (sealed a.bytes h).size < 16 := by omega
  have tagB : ¬ (sealed b.bytes k).size < 16 := by omega
  simp only [gcmAD, sealedList, associatedList, if_neg tagA, if_neg tagB] at statuses ⊢
  rw [sameInput.sealed] at statuses ⊢
  split
  · rfl
  · split <;> split <;> simp_all

theorem Entry.native_timing_serial {base copy gcm calls s t a b h k keyA keyB capacity}
    (entryA : Entry base copy gcm calls s a h keyA capacity) (entryB : Entry base copy gcm calls t b k keyB capacity)
    (sameInput : PublicInput s t a b h k)
    (success : (openMessage a.bytes h keyA capacity).1 = 0 ↔ (openMessage b.bytes k keyB capacity).1 = 0) :
    ∃ events outA outB, LinkedExecution (imageAt base copy gcm calls) s events outA ∧
      LinkedExecution (imageAt base copy gcm calls) t events outB ∧
      outA.pc = s.readReg64 .lr ∧ outB.pc = t.readReg64 .lr := by
  by_cases short : (sealed a.bytes h).size < 17
  · have shortB := sameInput.sealed ▸ short
    obtain ⟨alignedA, frameAlignedA, writableA, frameReadA⟩ := entryA.save_grants
    obtain ⟨rdHeaderA, rdPacketA, headerCountA, packetCountA⟩ := entryA.readCountFields
    obtain ⟨_, _, decodedA⟩ := entryA.matched
    obtain ⟨outA, traceA, runA, _, pcA, _, _, _, _, _, _, exactA⟩ :=
      short_native (copy := copy) (gcm := gcm) decodedA short entryA.pc entryA.live entryA.wrapperImage
        alignedA frameAlignedA writableA frameReadA rdHeaderA rdPacketA packetCountA headerCountA
    obtain ⟨alignedB, frameAlignedB, writableB, frameReadB⟩ := entryB.save_grants
    obtain ⟨rdHeaderB, rdPacketB, headerCountB, packetCountB⟩ := entryB.readCountFields
    obtain ⟨_, _, decodedB⟩ := entryB.matched
    obtain ⟨outB, traceB, runB, _, pcB, _, _, _, _, _, _, exactB⟩ :=
      short_native (copy := copy) (gcm := gcm) decodedB shortB entryB.pc entryB.live entryB.wrapperImage
        alignedB frameAlignedB writableB frameReadB rdHeaderB rdPacketB packetCountB headerCountB
    have same : traceA = traceB := by
      rw [exactA, exactB, same_prelude entryA entryB sameInput, privateStack, privateStack, sameInput.stack, sameInput.link]
    exact ⟨traceA, outA, outB, runA, same.symm ▸ runB, pcA, pcB⟩
  have enoughA := Nat.le_of_not_gt short
  have enoughB := sameInput.sealed ▸ enoughA
  obtain ⟨cpuA, beforeA, initialA, _, stagedA, prefixA⟩ := entryA.prepare_open enoughA
  obtain ⟨cpuB, beforeB, initialB, _, stagedB, prefixB⟩ := entryB.prepare_open enoughB
  obtain ⟨childA, loansA⟩ := entryA.open_at_staged stagedA initialA
  obtain ⟨childB, loansB⟩ := entryB.open_at_staged stagedB initialB
  have stack : cpuA.sp = cpuB.sp := stagedA.stack.trans ((congrArg (· - 1408#64) sameInput.stack).trans stagedB.stack.symm)
  have registers : ∀ r ∈ ([Reg.x0, .x1, .x2, .x3, .x4, .lr] : List Reg), cpuA.readReg64 r = cpuB.readReg64 r := by
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stagedA.key.trans (sameInput.keyPointer.trans stagedB.key.symm)
    · exact stagedA.nonce.trans ((congrArg (· + 16#64) sameInput.headerPointer).trans stagedB.nonce.symm)
    · exact stagedA.sealed.trans ((congrArg (· - 1408#64) sameInput.stack).trans stagedB.sealed.symm)
    · exact stagedA.associated.trans ((congrArg (· + 528#64) sameInput.headerPointer).trans stagedB.associated.symm)
    · exact stagedA.message.trans (sameInput.outputPointer.trans stagedB.message.symm)
    · exact stagedA.link.trans stagedB.link.symm
  obtain ⟨childTrace, returnedA, returnedB, ⟨runA, abiA, statusA, accessA⟩, ⟨runB, abiB, statusB, accessB⟩⟩ :=
    same_open_serial (base := base) (copy := copy) (calls := calls) childA childB loansA loansB registers stack
      sameInput.sealed sameInput.headerCount enoughA enoughB success
  obtain ⟨outA, tailA, leaveA, _, completeA, _, _, _, exactA⟩ :=
    entryA.finish_from_child initialA stagedA runA abiA accessA
  obtain ⟨outB, tailB, leaveB, _, completeB, _, _, _, exactB⟩ :=
    entryB.finish_from_child initialB stagedB runB abiB accessB
  have samePC := abiA.pc.trans ((registers .lr (by simp)).trans abiB.pc.symm)
  have sameSP := abiA.stack.trans (stack.trans abiB.stack.symm)
  have sameStatus : returnedA.readReg64 .x0 = returnedB.readReg64 .x0 := by
    rw [statusA, statusB, same_raw_status sameInput entryA.matched entryB.matched enoughA enoughB success]
  have sameTail : tailA = tailB := by
    rw [exactA, exactB, remap_events_public samePC sameSP sameStatus, privateStack, privateStack,
      sameInput.stack, sameInput.link]
  have sameBefore : beforeA = beforeB := prefixA.trans ((same_prefix entryA entryB sameInput).trans prefixB.symm)
  exact ⟨beforeA ++ childTrace ++ tailA, outA, outB, (initialA.append runA).append leaveA,
    (sameBefore.symm ▸ (sameTail.symm ▸ (initialB.append runB).append leaveB)),
    completeA.pc, completeB.pc⟩

theorem Entry.native_timing_scheduled {base copy gcm calls s t a b h k keyA keyB capacity}
    (entryA : Entry base copy gcm calls s a h keyA capacity)
    (entryB : Entry base copy gcm calls t b k keyB capacity)
    (sameInput : PublicInput s t a b h k)
    (success : (openMessage a.bytes h keyA capacity).1 = 0 ↔ (openMessage b.bytes k keyB capacity).1 = 0)
    (envA : BorrowEnvironment (parentScope base copy gcm s a.size capacity) (fun _ => True))
    (envB : BorrowEnvironment (parentScope base copy gcm t b.size capacity) (fun _ => True))
    (tickA tickB : Nat) :
    ∃ events outA outB, LinkedSchedule (imageAt base copy gcm calls) envA tickA s events outA ∧
      LinkedSchedule (imageAt base copy gcm calls) envB tickB t events outB ∧
      outA.pc = s.readReg64 .lr ∧ outB.pc = t.readReg64 .lr := by
  have transfer (scope : BorrowScope) : ChildBorrow scope scope := ⟨fun _ => id, fun _ => id⟩
  have sameProjected : PublicInput (projected base copy gcm s a.size capacity)
      (projected base copy gcm t b.size capacity) a b h k := by
    cases s
    cases t
    exact ⟨sameInput.headerPointer, sameInput.keyPointer, sameInput.packetPointer, sameInput.outputPointer,
      sameInput.stack, sameInput.link, sameInput.offset, sameInput.packetCount, sameInput.headerCount⟩
  obtain ⟨events, serialA, serialB, runA, runB, retA, retB⟩ :=
    entryA.project.native_timing_serial entryB.project sameProjected success
  obtain ⟨outA, scheduledA, cpuA, _, _⟩ := LinkedExecution.schedule_refined runA (transfer _)
    envA (projected_scoped base copy gcm s a.size capacity) tickA s
    (projection_projected base copy gcm s a.size capacity) entryA.refines
  obtain ⟨outB, scheduledB, cpuB, _, _⟩ := LinkedExecution.schedule_refined runB (transfer _)
    envB (projected_scoped base copy gcm t b.size capacity) tickB t
    (projection_projected base copy gcm t b.size capacity) entryB.refines
  exact ⟨events, outA, outB, scheduledA, scheduledB, (congrArg State.pc cpuA).symm.trans retA,
    (congrArg State.pc cpuB).symm.trans retB⟩

#print axioms Entry.native_timing_scheduled

end Discv5.MessageDecrypt.ARM64
