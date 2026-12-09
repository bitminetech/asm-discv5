import Proofs.Discv5ShellClockX86_64LinuxAmbient

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem patch_continuation {g : Grants} {s : Cpu} (entry : Entry g s) {a : Val}
    (peer : Peer s a) (b : BitVec 8) : continuation (patch s a b) = continuation s := by
  unfold continuation patch
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i fit
  apply Mem.read_write_ne
  intro eq
  apply peer.2.2.2.2
  rw [← eq]
  exact Discv5.ENREndpoint.X86_64.region_offset _ entry.returnValid i fit

theorem patch_entry {g : Grants} {s : Cpu} (entry : Entry g s) {a : Val}
    (peer : Peer s a) (b : BitVec 8) : Entry g (patch s a b) := by
  refine { entry with loaded := ?_, childLoaded := ?_, resume := ?_, returnOutside := ?_ }
  · intro i hi
    change (s.mem.write a b).read (s.rip + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne, entry.loaded i hi]
    intro eq
    apply peer.1
    rw [← eq]
    exact Discv5.ENREndpoint.X86_64.region_offset _ entry.codeValid i hi
  · intro i hi
    change (s.mem.write a b).read (childBase s.rip + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne, entry.childLoaded i hi]
    intro eq
    apply peer.2.1
    rw [← eq]
    exact Discv5.ENREndpoint.X86_64.region_offset _ entry.childCodeValid i hi
  · rw [patch_continuation entry peer b]
    exact entry.resume
  · rw [patch_continuation entry peer b]
    exact entry.returnOutside

theorem peer_frame {g : Grants} {s t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {trace : Transcript} (run : Completed s clock r t trace)
    {a : Val} (peer : Peer s a) (b : BitVec 8) :
    ∃ after other, Completed (patch s a b) clock r after other ∧ after.regs.rax = t.regs.rax ∧
      (∀ address, ¬(frame s.regs.rsp).Contains address → ¬(tick s).Contains address →
        after.mem.read address = (patch t a b).mem.read address) := by
  have patchedEntry := patch_entry entry peer b
  obtain ⟨after, other, done⟩ := completed_exists patchedEntry clock r
  have status := (completed_status entry clock r run).1
  have statusAfter := (completed_status patchedEntry clock r done).1
  have oldFrame := (completed_frame entry clock r run).1
  have newFrame := (completed_frame patchedEntry clock r done).1
  refine ⟨after, other, done, statusAfter.trans status.symm, ?_⟩
  intro address outsideFrame outsideTick
  have now := newFrame address outsideFrame outsideTick
  have before := oldFrame address outsideFrame outsideTick
  change after.mem.read address = (t.mem.write a b).read address
  rw [now]
  change (s.mem.write a b).read address = (t.mem.write a b).read address
  by_cases eq : address = a
  · subst address
    simp [Mem.read_write_same]
  · rw [Mem.read_write_ne _ _ _ _ eq, Mem.read_write_ne _ _ _ _ eq, before]

end Discv5.ShellClock.X86_64.Linux
