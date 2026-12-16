import Proofs.Discv5SendMessageARM64Context
import Proofs.Discv5BucketARM64Execute

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

structure Cursor (initial : State) (i : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc i
  live : s.status = .Running
  image : ImageLoaded initial.pc s.mem

variable {initial s : State} {i j : Site}

def update (s : State) (dst : BitVec 5) (value pc : Address) :=
  (s.writeReg64 (.gpr dst) value).setPC pc

theorem Cursor.reg (entry : SaveEntry initial) (start : Cursor initial i s)
    (dst : BitVec 5) (value : Address)
    (op : (program initial.pc).evalInst instructions[i.val]! s = (s.writeReg64 (.gpr dst) value).advancePC)
    (obs : observe s instructions[i.val]! = ⟨s.pc,none,none⟩)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := update s dst value (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [mark initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      update s dst value (sitePC initial.pc j) := by
    rw [op]
    change update s dst value (s.pc+4#64) = _
    rw [start.pc,site_edge _ i j _ edge]
  have step := retire_at entry i start.image start.live start.pc effect
  rw [obs,start.pc] at step
  exact ⟨step,rfl,start.live,start.image⟩

def putWord (s : State) (pc addr val : Address) :=
  (s.setMem (s.mem.write64 addr val)).setPC pc

private theorem store_eval (basePC : Address) (s : State) (src : Reg) (base : BitVec 5) (off : Address)
    (grant : s.mem.canWrite (s.readReg64 (.gpr base) + off) 8 = true) :
    (program basePC).evalInst (.str .X64 src (.Offset (.gpr base) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr base) + off) (s.readReg64 src))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 (.gpr base) + off) 8) then _ else _) = _
  rw [grant]
  rfl

theorem Cursor.store (entry : SaveEntry initial) (start : Cursor initial i s)
    (src : Reg) (dst : BitVec 5) (off addr val : Address)
    (address : s.readReg64 (.gpr dst) + off = addr) (value : s.readReg64 src = val)
    (op : instructions[i.val]! = .str .X64 src (.Offset (.gpr dst) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.pc j) addr val
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,none,some (addr,8)⟩] t ∧
    Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      putWord s (sitePC initial.pc j) addr val := by
    rw [op]
    change (program initial.pc).evalInst (.str .X64 src (.Offset (.gpr dst) off)) s = _
    rw [store_eval _ _ _ _ _ (by rw [address]; exact grant),address,value]
    change putWord s (s.pc+4#64) addr val = _
    rw [start.pc,site_edge _ i j _ edge]
  have obs : observe s instructions[i.val]! = ⟨sitePC initial.pc i,none,some (addr,8)⟩ := by
    rw [op]
    change (⟨s.pc,none,some (s.readReg64 (.gpr dst) + off,8)⟩ : Access) = _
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
      change 4*k.val+n < 372
      have := k.isLt
      omega
    have inside := offset_in entry.callerCodeValid fit
    change (callerCode initial).Contains (initial.pc + BitVec.ofNat 64 (4*k.val+n)) at inside
    rwa [BitVec.ofNat_add,← BitVec.add_assoc] at inside

theorem Cursor.call (entry : SaveEntry initial) (start : Cursor initial i s) (child : Child) (d : Address)
    (op : instructions[i.val]! = .bl d)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (target : BitVec.ofNat 64 (4*i.val) + d = -childOffset child) :
    Replay initial.pc (continuation initial) s [mark initial.pc i]
      ((s.writeReg64 .lr (sitePC initial.pc j)).setPC (childPC initial.pc child)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.writeReg64 .lr (sitePC initial.pc j)).setPC (childPC initial.pc child) := by
    rw [op]
    change (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+d) = _
    rw [start.pc,site_edge _ i j _ edge,sitePC,sitePC,BitVec.add_assoc,target,childPC,BitVec.sub_eq_add_neg]
  have step := retire_at entry i start.image start.live start.pc effect
  rw [op] at step
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at step
  rw [start.pc] at step
  exact step

end Discv5.SendMessage.ARM64
