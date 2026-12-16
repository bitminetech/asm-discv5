import Proofs.Discv5PacketEncodeARM64Retained
import Proofs.Discv5BucketARM64Replay

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed stack savedBytes saved_length read64_same write_bytes_preserves_read)

set_option maxRecDepth 34000
set_option maxHeartbeats 3200000

variable {targets : Children} {calls : CallWords} {s : State}

def OutsideStack (s : State) (addr : Addr) :=
  ∀ j < 8, ¬(stack s).Contains (addr + BitVec.ofNat 64 j)

structure GuardInputs (s : State) (flag n message cap : Addr) : Prop where
  flagAway : OutsideStack s (s.readReg64 .x0+32#64)
  countAway : flag = 2#64 → OutsideStack s (s.readReg64 .x0+216#64)
  msgAway : flag ≠ 1#64 → OutsideStack s (s.readReg64 .x3+16#64)
  capAway : OutsideStack s (s.readReg64 .x4)
  readFlag : s.mem.canRead (s.readReg64 .x0+32#64) 8 = true
  readCount : flag = 2#64 → s.mem.canRead (s.readReg64 .x0+216#64) 8 = true
  readMsg : flag ≠ 1#64 → s.mem.canRead (s.readReg64 .x3+16#64) 8 = true
  readCap : s.mem.canRead (s.readReg64 .x4) 8 = true
  loadFlag : s.mem.read64 (s.readReg64 .x0+32#64) = flag
  loadCount : flag = 2#64 → s.mem.read64 (s.readReg64 .x0+216#64) = n
  loadMsg : flag ≠ 1#64 → s.mem.read64 (s.readReg64 .x3+16#64) = message
  loadCap : s.mem.read64 (s.readReg64 .x4) = cap

theorem saved_read (entry : SaveEntry targets calls s) {addr : Addr} (away : OutsideStack s addr) :
    (pushed s 6).mem.read64 addr = s.mem.read64 addr := by
  rw [(setup_cursor s).2.2.1]
  apply read64_same
  intro j hj
  exact stack_prefix_outside entry (by rw [saved_length]; decide) (away j hj)

theorem saved_readable {addr : Addr} (read : s.mem.canRead addr 8 = true) :
    (pushed s 6).mem.canRead addr 8 = true := by
  rw [(setup_cursor s).2.2.1]
  exact write_bytes_preserves_read _ _ _ _ _ read

theorem saved_image (entry : SaveEntry targets calls s) : ImageLoaded s.pc calls (spilled s) :=
  caller_image_after_pushes entry (by rw [saved_length]; decide)

def entryTrace (s : State) (targets : Children) (flag : Addr) :=
  setupTrace s targets ++ inputTrace (pushed s 6) flag

theorem entry_path (entry : SaveEntry targets calls s)
    {flag n message cap : Addr} (data : GuardInputs s flag n message cap) :
    let t := inputs (pushed s 6) flag
    Path s.pc calls s (entryTrace s targets flag) t ∧ Cursor s.pc calls 16 t ∧
    t.readReg64 (.gpr 24) = flag ∧ Preflight t n message cap := by
  obtain ⟨pc,_,mem,live,_,_⟩ := setup_cursor s
  have start : Cursor s.pc calls 7 (pushed s 6) := by
    refine ⟨live.trans entry.running,pc,?_⟩
    rw [mem]; exact saved_image entry
  have loaded := (saved_read entry data.flagAway).trans data.loadFlag
  have first := input_path (s := (pushed s 6)) entry.relocations start (saved_readable data.readFlag) loaded
  refine ⟨(setup entry).append first.1,first.2,rfl,?_⟩
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro hs
    exact saved_readable (data.readCount hs)
  · intro hs
    exact (saved_read entry (data.countAway hs)).trans (data.loadCount hs)
  · intro h
    exact saved_readable (data.readMsg h)
  · intro h
    exact (saved_read entry (data.msgAway h)).trans (data.loadMsg h)
  · exact saved_readable data.readCap
  · exact (saved_read entry data.capAway).trans data.loadCap

end Discv5.PacketEncode.ARM64
