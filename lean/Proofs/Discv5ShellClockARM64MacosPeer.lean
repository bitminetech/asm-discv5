import Proofs.Discv5ShellClockARM64MacosFrame
import Proofs.Discv5NodeRemoveARM64Memory

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
open Discv5.Model.NodeRemove.ARM64 (write8_allPerm write8_canRead write8_canWrite write8_read32_other write8_read64_other)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem patch_loaded {m : Memory} {base : Address} {words : List (BitVec 32)} {size : Nat}
    (valid : (⟨base, size⟩ : Region).Valid) (fit : 4 * words.length ≤ size)
    (loaded : Loaded words base m) {a : Address} (outside : ¬ (⟨base, size⟩ : Region).Contains a) (b : BitVec 8) :
    Loaded words base (m.write8 a b) := by
  intro i
  obtain ⟨aligned, exec, bytes⟩ := loaded i
  refine ⟨aligned, (write8_allPerm m a _ b _ 4).trans exec, ?_⟩
  apply (write8_read32_other m a _ b ?_).trans bytes
  intro j hj equal
  apply outside
  rw [← equal]
  have bound : 4 * i.val + j < size := by have := i.isLt; omega
  have inside := Discv5.Bucket.ARM64.offset_in valid bound
  simpa only [Discv5.ShellNow.ARM64.System.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using inside

theorem patch_slot {m : Memory} {base api : Address} (valid : (⟨base, 8⟩ : Region).Valid)
    (address : m.read64 base = api) {a : Address} (outside : ¬ (⟨base, 8⟩ : Region).Contains a) (b : BitVec 8) :
    (m.write8 a b).read64 base = api := by
  apply (write8_read64_other m a base b ?_).trans address
  intro j hj equal
  apply outside
  rw [← equal]
  exact Discv5.Bucket.ARM64.offset_in valid hj

theorem patch_entry {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    {a : Address} (peer : Peer s a) (b : BitVec 8) : Entry clockAPI rngAPI (patch s a b) := by
  refine { entry with main := ?_, child := ?_, clockThunk := ?_, rngThunk := ?_, frameRead := ?_, frameWrite := ?_, childRead := ?_, childWrite := ?_, tickWrite := ?_, rngSlotRead := ?_, rngAddress := ?_, rngExecutable := ?_, clockSlotRead := ?_, clockAddress := ?_, clockExecutable := ?_, returnExecutable := ?_ }
  · exact patch_loaded entry.codeValid (by decide +kernel) entry.main peer.caller b
  · exact patch_loaded entry.childValid (by decide +kernel) entry.child peer.child b
  · exact patch_loaded entry.clockImportValid (by decide +kernel) entry.clockThunk peer.clockThunk b
  · exact patch_loaded entry.importValid (by decide +kernel) entry.rngThunk peer.rngThunk b
  · exact write8_canRead s.mem a _ b _ entry.frameRead
  · exact (write8_canWrite s.mem a _ b _).trans entry.frameWrite
  · exact write8_canRead s.mem a _ b _ entry.childRead
  · exact (write8_canWrite s.mem a _ b _).trans entry.childWrite
  · exact (write8_canWrite s.mem a _ b _).trans entry.tickWrite
  · exact write8_canRead s.mem a _ b _ entry.rngSlotRead
  · exact patch_slot entry.slotValid entry.rngAddress peer.rngSlot b
  · exact (write8_allPerm s.mem a _ b _ 4).trans entry.rngExecutable
  · exact write8_canRead s.mem a _ b _ entry.clockSlotRead
  · exact patch_slot entry.clockSlotValid entry.clockAddress peer.clockSlot b
  · exact (write8_allPerm s.mem a _ b _ 4).trans entry.clockExecutable
  · exact (write8_allPerm s.mem a _ b _ 4).trans entry.returnExecutable
theorem peer_outcome (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock random t trace)
    {a : Address} (peer : Peer s a) (b : BitVec 8) :
    ∃ after, Completed (patch s a b) clockAPI rngAPI clock random after trace ∧
      after.readReg64 .x0 = t.readReg64 .x0 ∧
      ∀ p, ¬ Borrowed s p → after.mem.cells p = (patch t a b).mem.cells p := by
  have e := patch_entry entry peer b
  have samePublic : PublicEq s (patch s a b) clockAPI clockAPI rngAPI rngAPI clock clock random random :=
    ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, Iff.rfl⟩
  have existsReplay : ∃ after otherTrace, Completed (patch s a b) clockAPI rngAPI clock random after otherTrace := by
    by_cases zero : Discv5.ShellNow.ARM64.System.result .macos clock.value = 0#64
    · obtain ⟨child, events, tr, done, abi, result, replay, status, pc, sp, restored, before, childTrace, after, bound⟩ := clock_zero_run callee e clock random zero
      exact ⟨_, tr, replay⟩
    · obtain ⟨child, events, tr, done, abi, result, replay, status, pc, sp, restored, bound, afterBound, before, childTrace, after⟩ := positive_run callee e clock random zero
      exact ⟨_, tr, replay⟩
  obtain ⟨actual, otherTrace, replay⟩ := existsReplay
  have traceEq := public_trace callee entry e samePublic run replay
  have statusEq := public_status callee entry e samePublic run replay
  have frame := universal_frame callee e clock random replay
  have oldFrame := universal_frame callee entry clock random run
  subst otherTrace
  refine ⟨_, replay, statusEq.symm, ?_⟩
  intro p outside
  have updated := frame p outside
  have same := oldFrame p outside
  have peerSame := oldFrame a peer.borrowed
  simp only [patch, State.setMem, Memory.write8, Memory.rawPerm] at updated ⊢
  rw [updated]
  simp only [same, peerSame]
end Discv5.ShellClock.ARM64.Macos
