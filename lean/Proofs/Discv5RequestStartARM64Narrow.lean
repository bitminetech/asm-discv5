import Proofs.Discv5RequestStartARM64Tag

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def written (s : State) (m : Memory) (pc : Address) := (s.setMem m).setPC pc

variable {initial s : State} {i j : Site}

theorem Cursor.write8 (entry : SaveEntry initial) (cur : Cursor initial i s)
    (src : BitVec 5) (off addr val : Address)
    (address : s.readReg64 (.gpr 23) + off = addr) (value : s.readReg64 (.gpr src) = val)
    (op : instructions[i.val]! = .str .B8 (.gpr src) (.Offset (.gpr 23) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (writable : s.mem.canWrite addr 1 = true)
    (image : ImageLoaded initial.pc (s.mem.write8 addr (val.truncate 8))) :
    let t := written s (s.mem.write8 addr (val.truncate 8)) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,none,some (addr,1)⟩] t ∧
      Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      written s (s.mem.write8 addr (val.truncate 8)) (sitePC initial.pc j) := by
    rw [op]
    change execInstWithSvc noSyscalls (.str .B8 (.gpr src) (.Offset (.gpr 23) off)) s = _
    have loc : s.readReg64 (.gpr 23#5) + off = addr := address
    simp [execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.writeSized,writable,State.advancePC,State.setPC,State.setMem,written,loc,value,
      cur.pc,site_edge _ _ _ 4#64 edge]
  have path := retire_at entry i cur.image cur.live cur.pc effect
  rw [op] at path
  change Replay _ _ _ [⟨s.pc,none,some (s.readReg64 (.gpr 23) + off,1)⟩] _ at path
  rw [cur.pc,address] at path
  exact ⟨path,rfl,cur.live,image⟩

theorem Cursor.write16 (entry : SaveEntry initial) (cur : Cursor initial i s)
    (src : BitVec 5) (off addr val : Address)
    (address : s.readReg64 (.gpr 23) + off = addr) (value : s.readReg64 (.gpr src) = val)
    (op : instructions[i.val]! = .str .H16 (.gpr src) (.Offset (.gpr 23) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (writable : s.mem.canWrite addr 2 = true)
    (image : ImageLoaded initial.pc (s.mem.write16 addr (val.truncate 16))) :
    let t := written s (s.mem.write16 addr (val.truncate 16)) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,none,some (addr,2)⟩] t ∧
      Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      written s (s.mem.write16 addr (val.truncate 16)) (sitePC initial.pc j) := by
    rw [op]
    change execInstWithSvc noSyscalls (.str .H16 (.gpr src) (.Offset (.gpr 23) off)) s = _
    have loc : s.readReg64 (.gpr 23#5) + off = addr := address
    simp [execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.writeSized,writable,State.advancePC,State.setPC,State.setMem,written,loc,value,
      cur.pc,site_edge _ _ _ 4#64 edge]
  have path := retire_at entry i cur.image cur.live cur.pc effect
  rw [op] at path
  change Replay _ _ _ [⟨s.pc,none,some (s.readReg64 (.gpr 23) + off,2)⟩] _ at path
  rw [cur.pc,address] at path
  exact ⟨path,rfl,cur.live,image⟩

theorem Cursor.write32 (entry : SaveEntry initial) (cur : Cursor initial i s)
    (src : BitVec 5) (off addr val : Address)
    (address : s.readReg64 (.gpr 23) + off = addr) (value : s.readReg64 (.gpr src) = val)
    (op : instructions[i.val]! = .str .W32 (.gpr src) (.Offset (.gpr 23) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (writable : s.mem.canWrite addr 4 = true)
    (image : ImageLoaded initial.pc (s.mem.write32 addr (val.truncate 32))) :
    let t := written s (s.mem.write32 addr (val.truncate 32)) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,none,some (addr,4)⟩] t ∧
      Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      written s (s.mem.write32 addr (val.truncate 32)) (sitePC initial.pc j) := by
    rw [op]
    change execInstWithSvc noSyscalls (.str .W32 (.gpr src) (.Offset (.gpr 23) off)) s = _
    have loc : s.readReg64 (.gpr 23#5) + off = addr := address
    simp [execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.writeSized,writable,State.advancePC,State.setPC,State.setMem,written,loc,value,
      cur.pc,site_edge _ _ _ 4#64 edge]
  have path := retire_at entry i cur.image cur.live cur.pc effect
  rw [op] at path
  change Replay _ _ _ [⟨s.pc,none,some (s.readReg64 (.gpr 23) + off,4)⟩] _ at path
  rw [cur.pc,address] at path
  exact ⟨path,rfl,cur.live,image⟩

end Discv5.RequestStart.ARM64
