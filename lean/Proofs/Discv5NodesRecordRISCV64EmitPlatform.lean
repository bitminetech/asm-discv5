import Proofs.Discv5NodesRecordRISCV64FindFrame
import Proofs.Discv5NodesRecordRISCV64Emit

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement stackPointer)
open Discv5.EmitFound.RISCV64 (PrivateStack nestedStack stack)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.OnAddNode (belowSP below_base)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

variable {l : Layout} {s t : Machine}

theorem emit_kept (h : EmitFound.RISCV64.Kept s t) : Kept s t := by
  refine ⟨fun reg fixed => h.registers reg ?_,h.tags,h.effects,h.cycles,h.choices⟩
  cases reg <;> first | rfl | contradiction

theorem emit_spill (v : l.Valid) (target : l.target = .riscv64)
    (sp : s.regs.get? .x2 = some l.childSP) (a : Address) (hit : PrivateStack s a) :
    l.childStack.Contains a := by
  have slot : stackPointer s = l.childSP := by simp [stackPointer,sp]
  rcases hit with h | h
  · rw [stack,slot] at h
    exact (Layout.child_loan v (n := 112) (by rw [target]; decide)).2 a h
  · have area := Layout.child_loan v (n := 224) (by rw [target]; decide)
    have eq : (l.childSP-112#64)-112#64 = l.childSP-224#64 := by rw [BitVec.sub_sub]; rfl
    simp only [nestedStack,stack,slot,eq,Region.Contains] at h
    apply area.2
    change (l.childSP-224#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-224#64).toNat + 224
    omega

end Discv5.NodesRecord.RISCV64
