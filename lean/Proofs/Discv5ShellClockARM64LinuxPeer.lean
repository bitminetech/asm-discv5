import Proofs.Discv5ShellClockARM64LinuxGrants
import Proofs.Discv5NodeRemoveARM64Memory

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Model.NodeRemove.ARM64 (write8_allPerm write8_canRead write8_canWrite write8_read32_other write8_cell_other)
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem patch_entry {s : State} (entry : Entry s) {a : Address} (peer : Peer s a) (b : BitVec 8) :
    Entry (patch s a b) := by
  refine { entry with image := ?_, childImage := ?_, frameRead := ?_, frameWrite := ?_, childRead := ?_, childWrite := ?_, tickWrite := ?_, returnExecutable := ?_ }
  · intro i
    obtain ⟨aligned, exec, bytes⟩ := entry.image i
    refine ⟨aligned, (write8_allPerm s.mem a _ b _ 4).trans exec, ?_⟩
    apply (write8_read32_other s.mem a _ b ?_).trans bytes
    intro j hj equal
    apply peer.1
    rw [← equal]
    have fit : 4 * i.val + j < (code s).size := by
      change 4 * i.val + j < 96
      have := i.isLt
      omega
    have inside := Discv5.Bucket.ARM64.offset_in entry.codeValid fit
    simpa only [code, sitePC, BitVec.ofNat_add, BitVec.add_assoc] using inside
  · intro i
    obtain ⟨aligned, exec, bytes⟩ := entry.childImage i
    refine ⟨aligned, (write8_allPerm s.mem a _ b _ 4).trans exec, ?_⟩
    apply (write8_read32_other s.mem a _ b ?_).trans bytes
    intro j hj equal
    apply peer.2.1
    rw [← equal]
    have fit : 4 * i.val + j < (childCode s).size := by
      change 4 * i.val + j < 68
      have := i.isLt
      omega
    have inside := Discv5.Bucket.ARM64.offset_in entry.childValid fit
    simpa only [childCode, Discv5.ShellNow.ARM64.Linux.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using inside
  · exact write8_canRead s.mem a _ b _ entry.frameRead
  · exact (write8_canWrite s.mem a _ b _).trans entry.frameWrite
  · exact write8_canRead s.mem a _ b _ entry.childRead
  · exact (write8_canWrite s.mem a _ b _).trans entry.childWrite
  · exact (write8_canWrite s.mem a _ b _).trans entry.tickWrite
  · exact (write8_allPerm s.mem a _ b _ 4).trans entry.returnExecutable

theorem peer_outcome (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace)
    {a : Address} (peer : Peer s a) (b : BitVec 8) :
    ∃ after, Completed (patch s a b) clock random after trace ∧
      after.readReg64 .x0 = t.readReg64 .x0 ∧ Restored t after ∧ ExtraSaved t after ∧
      after.vregs = t.vregs ∧ Result s after clock.reply random ∧
      ∀ p, ¬ Borrowed s p → after.mem.cells p = (patch t a b).mem.cells p := by
  have e := patch_entry entry peer b
  have samePublic : PublicEq s (patch s a b) clock clock random random := ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩
  obtain ⟨after, replay, status, frame⟩ := concurrent_replay callee entry e samePublic run
  have oldRestored := (universal_restored callee entry clock random run).2.2
  have newRestored := (universal_restored callee e clock random replay).2.2
  have oldExtra := universal_extra callee entry clock random run
  have newExtra := universal_extra callee e clock random replay
  have oldVector := universal_vregs callee entry clock random run
  have newVector := universal_vregs callee e clock random replay
  have result := (reference_all callee e clock random replay).1
  have oldFrame := universal_frame callee entry clock random run
  refine ⟨after, replay, status, ?_, ?_, ?_, ?_, ?_⟩
  · rcases oldRestored with ⟨a19,a20,a21,a22,a23,a24,a29⟩
    rcases newRestored with ⟨b19,b20,b21,b22,b23,b24,b29⟩
    exact ⟨b19.trans a19.symm, b20.trans a20.symm, b21.trans a21.symm,
      b22.trans a22.symm, b23.trans a23.symm, b24.trans a24.symm, b29.trans a29.symm⟩
  · intro r hr
    exact (newExtra r hr).trans (oldExtra r hr).symm
  · exact newVector.trans oldVector.symm
  · exact result
  · intro p outside
    have updated := frame p outside
    have same := oldFrame p outside
    have peerSame := oldFrame a peer.2.2
    simp only [patch, State.setMem, Memory.write8, Memory.rawPerm] at updated ⊢
    rw [updated]
    simp only [same, peerSame]

end Discv5.ShellClock.ARM64.Linux
