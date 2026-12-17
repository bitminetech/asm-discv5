import Proofs.Discv5RequestEndARM64Table

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.ARM64 (read32_agrees offset_in)

variable {initial s : State} {i j : Site}

theorem Cursor.load8 (entry : SaveEntry initial) (cur : Cursor initial i s)
    (dst src : BitVec 5) (off addr : Address) (val : BitVec 8) (valid : dst ≠ 31#5)
    (address : s.readReg64 (.gpr src) + off = addr) (value : s.mem.read8 addr = val)
    (op : instructions[i.val]! = .ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (grant : s.mem.canRead addr 1 = true) :
    let t := update s dst (val.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,some (addr,1),none⟩] t ∧
      Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      update s dst (val.zeroExtend 64) (sitePC initial.pc j) := by
    rw [op]
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) s = _
    rw [Discv5.Model.NodeCount.ARM64.eval_load8 s dst src off valid (by rw [address]; exact grant),
      cur.pc,site_edge _ i j _ edge,address,value]
    rfl
  have obs : observe s instructions[i.val]! = ⟨sitePC initial.pc i,some (addr,1),none⟩ := by
    rw [op]
    change (⟨s.pc,some (s.readReg64 (.gpr src) + off,1),none⟩ : Access) = _
    rw [address,cur.pc]
  have path := retire_at entry i cur.image cur.live cur.pc effect
  rw [obs] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def putOctet (s : State) (pc addr : Address) (val : BitVec 8) :=
  (s.setMem (s.mem.write8 addr val)).setPC pc

theorem Cursor.store8 (entry : SaveEntry initial) (start : Cursor initial i s)
    (src : Reg) (dst : BitVec 5) (off addr : Address) (val : BitVec 8)
    (address : s.readReg64 (.gpr dst) + off = addr) (value : (s.readReg64 src).truncate 8 = val)
    (op : instructions[i.val]! = .str .B8 src (.Offset (.gpr dst) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (grant : s.mem.canWrite addr 1 = true)
    (sep : ¬(callerCode initial).Contains addr) :
    let t := putOctet s (sitePC initial.pc j) addr val
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,none,some (addr,1)⟩] t ∧
    Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      putOctet s (sitePC initial.pc j) addr val := by
    rw [op]
    change execInstWithSvc noSyscalls (.str .B8 src (.Offset (.gpr dst) off)) s = _
    simp [execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.writeSized,address,value,grant,State.advancePC,State.setPC,State.setMem,
      putOctet,start.pc,site_edge _ _ _ 4#64 edge]
  have step := retire_at entry i start.image start.live start.pc effect
  rw [op] at step
  change Replay _ _ _ [⟨s.pc,none,some (s.readReg64 (.gpr dst)+off,1)⟩] _ at step
  rw [start.pc,address] at step
  refine ⟨step,rfl,start.live,?_⟩
  change ImageLoaded initial.pc (s.mem.write8 addr val)
  intro k
  obtain ⟨align,exec,encoded⟩ := start.image k
  refine ⟨align,?_,?_⟩
  · change (s.mem.writeBytes addr [val]).canExec _ 4 = true
    unfold Memory.canExec
    rwa [Discv5.Copy.ARM64.writeBytes_allPerm]
  apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
  intro n hn
  have fit : 4*k.val+n < (callerCode initial).size := by
    change 4*k.val+n < 284
    have := k.isLt
    omega
  have inside := offset_in entry.callerCodeValid fit
  change (callerCode initial).Contains (initial.pc + BitVec.ofNat 64 (4*k.val+n)) at inside
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at inside
  have diff : sitePC initial.pc k + BitVec.ofNat 64 n ≠ addr :=
    fun eq => sep (eq ▸ inside)
  simp [Memory.write8,diff]

end Discv5.RequestEnd.ARM64
