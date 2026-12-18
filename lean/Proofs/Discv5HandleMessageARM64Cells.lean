import Proofs.Discv5HandleMessageARM64Word

namespace Discv5.HandleMessage.ARM64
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
    (grant : s.mem.canRead addr 1 = true) (fixed : i.val ≠ 33 := by decide) :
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
  have path := retire_at entry i cur.image cur.live cur.pc effect fixed
  rw [obs] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

theorem Cursor.jumpAt {initial s : State} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (delta : Address)
    (op : instructions[i.val]! = .b delta)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) (fixed : i.val ≠ 33 := by decide) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [mark initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      s.setPC (sitePC initial.pc j) := by
    rw [op]
    change s.setPC (s.pc + delta) = _
    rw [cur.pc,site_edge _ i j _ edge]
  have path := retire_at entry i cur.image cur.live cur.pc effect fixed
  rw [op,show observe s (.b delta) = mark initial.pc i from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.HandleMessage.ARM64
