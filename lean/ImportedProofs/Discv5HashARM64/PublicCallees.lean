import ImportedProofs.Discv5HashARM64.Serial
import ImportedProofs.Discv5ARM64SHA256Schedule

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (call_public_trace)
open Discv5.ARM64.SHA256 (LinkedCall sha_linked_public)

structure PublicEq (left right : State) : Prop where
  source : left.readReg64 .x0 = right.readReg64 .x0
  count : left.readReg64 .x1 = right.readReg64 .x1
  destination : digestAddress left = digestAddress right
  stack : left.sp = right.sp
  selector : selector left = selector right
  returnAddress : left.readReg64 .lr = right.readReg64 .lr

theorem copy_public {base target : Address} {calls : CallWords} {s t sOut tOut : State}
    {sEvents tEvents : List Discv5.Copy.ARM64.Observation}
    (left : RawCopyEntry base target calls s) (right : RawCopyEntry base target calls t)
    (same : PublicEq s t)
    (sDone : Discv5.Copy.ARM64.Completed (copyState s target) sOut sEvents)
    (tDone : Discv5.Copy.ARM64.Completed (copyState t target) tOut tEvents) :
    sEvents = tEvents := by
  have data : Discv5.Copy.ARM64.PublicEq (copyState s target) (copyState t target) := by
    refine ⟨rfl, ?_, same.source, congrArg BitVec.toNat same.count, ?_, ?_⟩
    · change stackPayloadAddress s = stackPayloadAddress t
      simp [stackPayloadAddress, stackInputAddress, same.stack]
    · change stackInputAddress s = stackInputAddress t
      simp [stackInputAddress, same.stack]
    · change s.pc + 72#64 + 4#64 = t.pc + 72#64 + 4#64
      rw [left.atBase, right.atBase]
  exact (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _
    (copy_entry left) (copy_entry right) data sDone tDone).1

theorem digest_public {base target sha keccak : Address} {calls : CallWords} {s t sCopied tCopied : State}
    {sCopy tCopy : List Discv5.Copy.ARM64.Observation}
    (left : RawCopyEntry base target calls s) (right : RawCopyEntry base target calls t)
    (same : PublicEq s t)
    (sDone : Discv5.Copy.ARM64.Completed (copyState s target) sCopied sCopy)
    (tDone : Discv5.Copy.ARM64.Completed (copyState t target) tCopied tCopy) :
    Crypto.Keccak256.ARM64.SamePublicCall (digestChild s sCopied sha keccak) (digestChild t tCopied sha keccak) (message s) (message t) := by
  have sArgs := copy_return_registers left sDone
  have tArgs := copy_return_registers right tDone
  have ⟨_, sSP, sInput, sDigest, _, _⟩ := digest_child_registers sArgs sha keccak
  have ⟨_, tSP, tInput, tDigest, _, _⟩ := digest_child_registers tArgs sha keccak
  have sp : stackInputAddress s = stackInputAddress t := by simp [stackInputAddress, same.stack]
  have resume {q copied : State} {events : List Discv5.Copy.ARM64.Observation}
      (entry : RawCopyEntry base target calls q)
      (done : Discv5.Copy.ARM64.Completed (copyState q target) copied events) : copied.pc = base + 76#64 := by
    have pc := done.2.1
    change copied.pc = q.pc + 72#64 + 4#64 at pc
    rw [entry.atBase, BitVec.add_assoc] at pc
    exact pc
  refine ⟨sSP.trans (sp.trans tSP.symm), sInput.trans (sp.trans tInput.symm),
    sDigest.trans (same.destination.trans tDigest.symm), ?_, rfl, ?_⟩
  · rw [digest_child_link sArgs (resume left sDone), digest_child_link tArgs (resume right tDone), same.selector]
  · simp [message, stackInput, input, same.count]

theorem sha_public {base target sha keccak : Address} {calls : CallWords}
    {s t sCopied tCopied sOut tOut : State}
    {sCopy tCopy : List Discv5.Copy.ARM64.Observation} {sEvents tEvents : List InstructionObservation}
    {sFP tFP : BitVec 32}
    (left : RawCopyEntry base target calls s) (right : RawCopyEntry base target calls t)
    (same : PublicEq s t)
    (sDone : Discv5.Copy.ARM64.Completed (copyState s target) sCopied sCopy)
    (tDone : Discv5.Copy.ARM64.Completed (copyState t target) tCopied tCopy)
    (sResources : ShaResources sha s) (tResources : ShaResources sha t)
    (selected : selector s = 0#64)
    (sRan : LinkedCall sha (digestChild s sCopied sha keccak) (message s) 328 sFP sOut sEvents)
    (tRan : LinkedCall sha (digestChild t tCopied sha keccak) (message t) 328 tFP tOut tEvents) :
    sEvents = tEvents := by
  have context := digest_public left right same sDone tDone (sha := sha) (keccak := keccak)
  exact sha_linked_public sha _ _ _ _ _ _ _ _ _ _ _ _
    (sha_entry left sResources sDone selected).1
    (sha_entry right tResources tDone (same.selector.symm.trans selected)).1
    sRan tRan ⟨context.input, context.output, context.stack, context.link, context.offset, context.count⟩

theorem keccak_public {base target sha keccak : Address} {calls : CallWords}
    {s t sCopied tCopied sOut tOut : State}
    {sCopy tCopy : List Discv5.Copy.ARM64.Observation} {sEvents tEvents : List InstructionObservation}
    (left : RawCopyEntry base target calls s) (right : RawCopyEntry base target calls t)
    (same : PublicEq s t)
    (sDone : Discv5.Copy.ARM64.Completed (copyState s target) sCopied sCopy)
    (tDone : Discv5.Copy.ARM64.Completed (copyState t target) tCopied tCopy)
    (sResources : KeccakResources keccak s) (tResources : KeccakResources keccak t)
    (selected : selector s ≠ 0#64)
    (sRan : LinkedKeccak keccak (digestChild s sCopied sha keccak) (message s) sOut sEvents)
    (tRan : LinkedKeccak keccak (digestChild t tCopied sha keccak) (message t) tOut tEvents) :
    sEvents = tEvents := by
  have context := digest_public left right same sDone tDone (sha := sha) (keccak := keccak)
  have ⟨sEntry, sSeparate⟩ := actual_call_entry (keccak_entry (sha := sha) left sResources sDone selected).1
  have ⟨tEntry, tSeparate⟩ := actual_call_entry
    (keccak_entry (sha := sha) right tResources tDone (fun h => selected (same.selector.trans h))).1
  obtain ⟨code, identified, sRetired, _⟩ := sRan.native
  obtain ⟨codeB, identifiedB, tRetired, _⟩ := tRan.native
  cases Option.some.inj (identifiedB.symm.trans identified)
  exact sRetired.observed_trace.trans ((call_public_trace identified sEntry tEntry context sSeparate tSeparate).trans
    tRetired.observed_trace.symm)

end Discv5.Hash.ARM64
