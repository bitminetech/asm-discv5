import Proofs.Discv5NodesRecordARM64Inspect

namespace Discv5.NodesRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation stack setupTrace pushed savedBytes saved_length
  write_bytes_preserves_read read64_same)
open Discv5.Copy.ARM64 (writeBytes_perm)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000

variable {l : Layout} {s : State}

theorem large (v : l.Valid) (h : HeaderEntry l s) (d : Descriptor l)
    (grant : s.mem.canRead (l.item.base+16#64) 8 = true)
    (length : s.mem.read64 (l.item.base+16#64) = d.length)
    (big : 300 < (total d.length).toNat) :
    (∀ dec ver input, NodesRecord.reference dec ver input l.descriptor = ignored input) ∧
    ∃ t, Replay s.pc (continuation s) s (inspectTrace l s d.length ++ finishTrace s) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s ∧
      (∀ a, ¬l.saved.Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ (inspectTrace l s d.length ++ finishTrace s).length = 33 := by
  have long : 55 < d.length.toNat := by
    rw [d.size v,d.view.size] at big
    have := (width_bounds d.length).2
    omega
  obtain ⟨u,path,done⟩ := inspect v h d grant length
  have cursor := done.cursor
  rw [totalTarget,if_pos big] at cursor
  have bound : (inspectTrace l s d.length ++ finishTrace s).length = 33 := by
    rw [inspectTrace,if_pos long]
    rfl
  obtain ⟨t,last,pc,sp,live,mem,value,regs,x18,kept⟩ := finish h.save cursor
  refine ⟨d.oversized v big,t,path.append last,pc,sp,live,value.trans done.arg,regs,
    x18.trans done.x18,kept.trans done.platform,?_,?_,bound⟩
  · intro a outside
    rw [← saved_region h] at outside
    rw [mem,done.mem]
    exact stack_prefix_outside h.save (bytes := savedBytes s 6) (by rw [saved_length]; decide) outside
  · intro a
    rw [mem,done.mem]
    exact writeBytes_perm s.mem (stack s).base a (savedBytes s 6)

end Discv5.NodesRecord.ARM64
