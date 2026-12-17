import Proofs.Discv5OnFindNodeARM64Word

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.ARM64 (read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)
open Discv5.Action.ARM64 (store_gpr)

variable {initial s : State} {i j : Site}

theorem Cursor.loadIndex (entry : SaveEntry initial) (cur : Cursor initial i s)
    (dst src idx : BitVec 5) (addr val : Address)
    (address : s.readReg64 (.gpr src) + (s.readReg64 (.gpr idx) <<< 3) = addr) (value : s.mem.read64 addr = val)
    (op : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.RegOffset (.gpr src) (.gpr idx) .UXTX 3))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (grant : s.mem.canRead addr 8 = true) :
    let t := update s dst val (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,some (addr,8),none⟩] t ∧
      Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      update s dst val (sitePC initial.pc j) := by
    rw [op]
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.RegOffset (.gpr src) (.gpr idx) .UXTX 3)) s = _
    simp [execInstWithSvc,evalAddrMode,extendVal,checkAddrSPAligned,AddrMode.baseReg,
      checkRegSPAligned,MemWidth.bytes,Memory.readSized,State.writeReg]
    rw [address,grant,value,if_neg (by decide)]
    change update s dst val (s.pc+4#64) = _
    rw [cur.pc,site_edge _ i j _ edge]
  have obs : observe s instructions[i.val]! = ⟨sitePC initial.pc i,some (addr,8),none⟩ := by
    rw [op]
    change (⟨s.pc,some (s.readReg64 (.gpr src) + (s.readReg64 (.gpr idx) <<< 3),8),none⟩ : Access) = _
    rw [address,cur.pc]
  have path := retire_at entry i cur.image cur.live cur.pc effect
  rw [obs] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

theorem Cursor.storeIndex (entry : SaveEntry initial) (start : Cursor initial i s)
    (src : Reg) (dst idx : BitVec 5) (addr val : Address)
    (address : s.readReg64 (.gpr dst) + (s.readReg64 (.gpr idx) <<< 3) = addr) (value : s.readReg64 src = val)
    (op : instructions[i.val]! = .str .X64 src (.RegOffset (.gpr dst) (.gpr idx) .UXTX 3))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.pc j) addr val
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,none,some (addr,8)⟩] t ∧
    Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      putWord s (sitePC initial.pc j) addr val := by
    rw [op]
    change (if !(s.mem.canWrite (s.readReg64 (.gpr dst) + (s.readReg64 (.gpr idx) <<< 3)) 8) then _ else _) = _
    rw [address,grant]
    change putWord s (s.pc+4#64) (s.readReg64 (.gpr dst) + (s.readReg64 (.gpr idx) <<< 3)) (s.readReg64 src) = _
    rw [address,value]
    rw [start.pc,site_edge _ i j _ edge]
  have obs : observe s instructions[i.val]! = ⟨sitePC initial.pc i,none,some (addr,8)⟩ := by
    rw [op]
    change (⟨s.pc,none,some (s.readReg64 (.gpr dst) + (s.readReg64 (.gpr idx) <<< 3),8)⟩ : Access) = _
    rw [address,start.pc]
  have step := retire_at entry i start.image start.live start.pc effect
  rw [obs] at step
  refine ⟨step,rfl,start.live,?_⟩
  change ImageLoaded initial.pc (s.mem.write64 addr val)
  rw [write64_bytes]
  intro k
  obtain ⟨align,exec,encoded⟩ := start.image k
  refine ⟨align,?_,?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro n hn
    apply writeBytes_outside
    rintro ⟨z,hz,eq⟩
    apply sep z hz
    rw [← eq]
    have fit : 4*k.val+n < (callerCode initial).size := by
      change 4*k.val+n < 432
      have := k.isLt
      omega
    have inside := offset_in entry.callerCodeValid fit
    change (callerCode initial).Contains (initial.pc + BitVec.ofNat 64 (4*k.val+n)) at inside
    rwa [BitVec.ofNat_add,← BitVec.add_assoc] at inside

end Discv5.OnFindNode.ARM64
