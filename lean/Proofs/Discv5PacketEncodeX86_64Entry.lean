import Proofs.Discv5PacketEncodeX86_64Retained

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged)

set_option maxRecDepth 34000
set_option maxHeartbeats 3200000

variable {targets : Children} {calls : CallWords} {s : Cpu}

def OutsideStack (s : Cpu) (addr : Val) :=
  ∀ j < 8, ¬(stack s).Contains (addr + BitVec.ofNat 64 j)

structure GuardInputs (s : Cpu) (flag n message cap : Val) : Prop where
  flagAway : OutsideStack s (s.regs.rdi+32#64)
  countAway : flag = 2#64 → OutsideStack s (s.regs.rdi+216#64)
  msgAway : flag ≠ 1#64 → OutsideStack s (s.regs.rcx+16#64)
  capAway : OutsideStack s (s.regs.r8)
  canon : ∀ i, canonical (sitePC s.rip i) = true
  scratch : Scratch s.rip (stack s).base s.regs.rcx s.regs.r8
  loadFlag : s.mem.readSize .q (s.regs.rdi+32#64) = flag
  loadCount : flag = 2#64 → s.mem.readSize .q (s.regs.rdi+216#64) = n
  loadMsg : flag ≠ 1#64 → s.mem.readSize .q (s.regs.rcx+16#64) = message
  loadCap : s.mem.readSize .q (s.regs.r8) = cap

theorem saved_read (entry : SaveEntry targets calls s) {addr : Val} (away : OutsideStack s addr) :
    (frameState s).mem.readSize .q addr = s.mem.readSize .q addr := by
  rw [(setup_cursor s).2.2.1]
  apply read_word_unchanged
  intro j hj
  exact spills_outside entry 6 (by decide) (away j hj)

def entryTrace (s : Cpu) (flag : Val) :=
  (prologueTrace s 6 ++ [(afterPush s 6,⟨.bin .sub .q (.reg .rsp) (.imm 2376),7⟩)]) ++ inputTrace (frameState s) flag

theorem entry_path (entry : SaveEntry targets calls s)
    {flag n message cap : Val} (data : GuardInputs s flag n message cap) :
    let t := inputs (frameState s) flag
    Path s.rip s (entryTrace s flag) t ∧ Cursor s.rip calls 14 t ∧
    t.regs.r15 = flag ∧ Preflight s.rip t n message cap := by
  obtain ⟨pc,sp,_,live,_,_⟩ := setup_cursor s
  have start : Cursor s.rip calls 7 (frameState s) := by
    refine ⟨live.trans entry.running,pc,?_⟩
    exact afterPush_image entry 6 (by decide)
  have loaded := (saved_read entry data.flagAway).trans data.loadFlag
  have first := input_path (s := (frameState s)) entry.relocations start loaded
  refine ⟨(setup entry).append first.1,first.2,rfl,?_⟩
  refine ⟨rfl,data.canon,?_,?_,?_,?_⟩
  · change Scratch s.rip (frameState s).regs.rsp s.regs.rcx s.regs.r8
    rw [sp]; exact data.scratch
  · intro hs
    exact (saved_read entry (data.countAway hs)).trans (data.loadCount hs)
  · intro h
    exact (saved_read entry (data.msgAway h)).trans (data.loadMsg h)
  · exact (saved_read entry data.capAway).trans data.loadCap

end Discv5.PacketEncode.X86_64
