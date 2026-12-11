import ImportedProofs.Discv5SendWhoareyouARM64.CTR
import ImportedProofs.Discv5SendWhoareyouARM64.Branches
import Equal.Discv5CopyARM64
import Equal.Discv5SendPacketARM64
import Proofs.Discv5CopyARM64Memory
import Proofs.Discv5CopyARM64Replay

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64 (Observation Granted readBytes destination source size continuation kept Within)

theorem linked_copy {s : State} (entry : Discv5.Copy.ARM64.Entry s) :
    ∃ (out : State) (trace : List Observation), Discv5.Copy.ARM64.Completed s out trace ∧
      trace.length ≤ 5 * size s + 4 ∧ out.pc = continuation s ∧ kept out = kept s ∧
      destination out = destination s + BitVec.ofNat 64 (size s) ∧
      readBytes out.mem (destination s) (size s) = readBytes s.mem (source s) (size s) ∧
      (∀ event ∈ trace, Granted s event) ∧
      (∀ a, ¬Within (destination s) (size s) a → out.mem.cells a = s.mem.cells a) ∧
      (∀ a, out.mem.perm a = s.mem.perm a) := by
  have checked := _root_.ARM64.discv5_copy.equal
  obtain ⟨out, trace, ran, _, _, bound, _⟩ := checked.termination s entry
  obtain ⟨next, bytes⟩ := checked.reference s out trace entry ran
  obtain ⟨pc, regs⟩ := checked.abi s out trace entry ran
  exact ⟨out, trace, ran, bound, pc, regs, next, bytes, checked.memorySafety s out trace entry ran⟩

theorem copy_memory {s out : State} {events : List Observation} (entry : Discv5.Copy.ARM64.Entry s)
    (ran : Discv5.Copy.ARM64.Completed s out events) :
    out.mem = s.mem.writeBytes (destination s) (readBytes s.mem (source s) (size s)) := by
  have equal := _root_.ARM64.discv5_copy.equal
  obtain ⟨final, trace, _, _, _, _, unique, _⟩ := equal.termination s entry
  obtain ⟨reference, replay, pc, kept, result, _⟩ := Discv5.Copy.ARM64.wholeCall entry.cursor rfl
  have completed : Discv5.Copy.ARM64.Completed s reference _ := ⟨replay, pc, Discv5.Copy.ARM64.kept_status kept |>.trans entry.cursor.live.running⟩
  obtain ⟨first, _⟩ := unique _ _ ran
  obtain ⟨second, _⟩ := unique _ _ completed
  rw [first, ← second]
  exact result

open Discv5.SendPacket.ARM64 (Transcript Result Inputs Completed executionBound)

theorem linked_enqueue {actual : Nat} {s : State} {challenge : Challenge}
    (entry : Discv5.SendPacket.ARM64.Entry actual s)
    (args : Inputs s challenge.destination challenge.padding challenge.wireBytes) :
    ∃ (out : State) (trace : Transcript), Completed s out trace ∧ trace.length ≤ executionBound s ∧
      Result s out challenge.destination challenge.padding challenge.wireBytes ∧
      out.status = .Running ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have checked := _root_.ARM64.discv5_send_packet.equal
  obtain ⟨out, trace, ran, bound, _⟩ := checked.termination actual s entry
  exact ⟨out, trace, ran, bound, checked.reference actual s out trace _ _ _ entry args ran,
    checked.abi actual s out trace entry ran⟩

end Discv5.SendWhoareyou.ARM64
