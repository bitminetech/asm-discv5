import Proofs.Discv5HandleMessageARM64Context
import Proofs.Discv5BucketARM64Execute

namespace Discv5.HandleMessage.ARM64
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
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) (fixed : i.val ≠ 33 := by decide) :
    let t := update s dst value (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [mark initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      update s dst value (sitePC initial.pc j) := by
    rw [op]
    change update s dst value (s.pc+4#64) = _
    rw [start.pc,site_edge _ i j _ edge]
  have step := retire_at entry i start.image start.live start.pc effect fixed
  rw [obs,start.pc] at step
  exact ⟨step,rfl,start.live,start.image⟩

theorem Cursor.call (entry : SaveEntry initial) (start : Cursor initial i s) (child : Child) (d : Address)
    (op : instructions[i.val]! = .bl d)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (target : BitVec.ofNat 64 (4*i.val) + d = -childOffset child) (fixed : i.val ≠ 33 := by decide) :
    Replay initial.pc (continuation initial) s [mark initial.pc i]
      ((s.writeReg64 .lr (sitePC initial.pc j)).setPC (childPC initial.pc child)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.writeReg64 .lr (sitePC initial.pc j)).setPC (childPC initial.pc child) := by
    rw [op]
    change (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+d) = _
    rw [start.pc,site_edge _ i j _ edge,sitePC,sitePC,BitVec.add_assoc,target,childPC,BitVec.sub_eq_add_neg]
  have step := retire_at entry i start.image start.live start.pc effect fixed
  rw [op] at step
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at step
  rw [start.pc] at step
  exact step

end Discv5.HandleMessage.ARM64
