import Proofs.Discv5SetEndpointRISCV64CallerGrants

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

/-- Natural-number coordinates for both active frames. The deepest child
stack byte lies 240 bytes below the incoming stack pointer, with no wrap. -/
theorem stack_frame_geometry {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    (stack s).base.toNat + 240 = (stackPointer s).toNat ∧
    (localStack s).base.toNat + 128 = (stackPointer s).toNat ∧
    (stack s).base.toNat + 112 = (localStack s).base.toNat := by
  have below := entry.stackBelow
  have deep := stack_nat entry
  have nearby := local_stack_nat entry
  omega

theorem child_frame_geometry {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base) :
    (Discv5.EntrySet.RISCV64.stack u).base.toNat + 240 = (stackPointer s).toNat ∧
    (Discv5.EntrySet.RISCV64.stack u).base.toNat + 112 = (localStack s).base.toNat := by
  rw [child_stack_base sp]
  exact ⟨(stack_frame_geometry entry).1,(stack_frame_geometry entry).2.2⟩

end Discv5.SetEndpoint.RISCV64
