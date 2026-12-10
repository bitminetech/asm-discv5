import Proofs.Discv5ShellClockX86_64WindowsProgress

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem patch_byte (s : Cpu) (a : Val) (b : BitVec 8) (r : Region)
    (valid : r.Valid) (outside : ¬ r.Contains a) (i : Nat) (hi : i < r.size) :
    (patch s a b).mem.read (r.base + BitVec.ofNat 64 i) = s.mem.read (r.base + BitVec.ofNat 64 i) := by
  change (s.mem.write a b).read _ = _
  apply Mem.read_write_ne
  intro eq
  apply outside
  rw [← eq]
  exact region_offset _ valid i hi

theorem patch_word (s : Cpu) (a : Val) (b : BitVec 8) (r : Region)
    (valid : r.Valid) (size : r.size = 8) (outside : ¬ r.Contains a) :
    (patch s a b).mem.readSize .q r.base = s.mem.readSize .q r.base := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  exact patch_byte s a b r valid outside i (by omega)

theorem patch_continuation {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s)
    {a : Val} (peer : Peer s a) (b : BitVec 8) : continuation (patch s a b) = continuation s := by
  exact patch_word s a b (returnSlot s.regs.rsp) (entry.valid _ (by simp)) rfl peer.2.2.2.2.2.2.2.2.2

theorem patch_entry {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s)
    {a : Val} (peer : Peer s a) (b : BitVec 8) : Entry g clockAPI rngAPI (patch s a b) := by
  refine { entry with main := ?_, child := ?_, clockImport := ?_, rngImport := ?_, clockValue := ?_, rngValue := ?_, resume := ?_, returnOutside := ?_, returnNotAPI := ?_ }
  · intro i hi
    change (patch s a b).mem.read ((text s.rip).base + BitVec.ofNat 64 i) = _
    rw [patch_byte s a b (text s.rip) (entry.valid _ (by simp)) peer.1 i hi]
    exact entry.main i hi
  · intro i hi
    change (patch s a b).mem.read ((childText s.rip).base + BitVec.ofNat 64 i) = _
    rw [patch_byte s a b (childText s.rip) (entry.valid _ (by simp)) peer.2.1 i hi]
    exact entry.child i hi
  · intro i hi
    change (patch s a b).mem.read ((clockThunk s.rip).base + BitVec.ofNat 64 i) = _
    rw [patch_byte s a b (clockThunk s.rip) (entry.valid _ (by simp)) peer.2.2.2.2.1 i hi]
    exact entry.clockImport i hi
  · intro i hi
    change (patch s a b).mem.read ((rngThunk s.rip).base + BitVec.ofNat 64 i) = _
    rw [patch_byte s a b (rngThunk s.rip) (entry.valid _ (by simp)) peer.2.2.1 i hi]
    exact entry.rngImport i hi
  · change (patch s a b).mem.readSize .q (clockSlot s.rip).base = _
    rw [patch_word s a b (clockSlot s.rip) (entry.valid _ (by simp)) rfl peer.2.2.2.2.2.1]
    exact entry.clockValue
  · change (patch s a b).mem.readSize .q (rngSlot s.rip).base = _
    rw [patch_word s a b (rngSlot s.rip) (entry.valid _ (by simp)) rfl peer.2.2.2.1]
    exact entry.rngValue
  · rw [patch_continuation entry peer b]
    exact entry.resume
  · rw [patch_continuation entry peer b]
    exact entry.returnOutside
  · rw [patch_continuation entry peer b]
    exact entry.returnNotAPI

theorem peer_frame {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace)
    {a : Val} (peer : Peer s a) (b : BitVec 8) :
    ∃ after other, Completed (patch s a b) clockAPI rngAPI clock r after other ∧ after.regs.rax = t.regs.rax ∧
      (∀ address, ¬(frame s.regs.rsp).Contains address → ¬(childFrame s.regs.rsp).Contains address →
        ¬(tick s).Contains address → after.mem.read address = (patch t a b).mem.read address) := by
  have patchedEntry := patch_entry entry peer b
  obtain ⟨after, other, done, _, _, _, _, _, _, _, _⟩ := completed_exists patchedEntry clock r checked
  have old := completed_properties entry clock r checked run
  have fresh := completed_properties patchedEntry clock r checked done
  refine ⟨after, other, done, fresh.1.1.trans old.1.1.symm, ?_⟩
  intro address outsideFrame outsideChild outsideTick
  have now := fresh.2.2.2.2.1 address outsideFrame outsideChild outsideTick
  have before := old.2.2.2.2.1 address outsideFrame outsideChild outsideTick
  change after.mem.read address = (t.mem.write a b).read address
  rw [now]
  change (s.mem.write a b).read address = (t.mem.write a b).read address
  by_cases eq : address = a
  · subst address
    simp [Mem.read_write_same]
  · rw [Mem.read_write_ne _ _ _ _ eq, Mem.read_write_ne _ _ _ _ eq, before]

end Discv5.ShellClock.X86_64.Windows
