import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64
import Equal.Discv5EntrySetRISCV64
import Equal.Discv5SetEndpointRISCV64
import Equal.Discv5EmitRecordRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64 (RegisterSlots RegistersPresent)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

variable {layout : TranslatedMemory} {m n : RegisterMachine} {s : CPU}
    {p : Placement} {base : Addr}

theorem entry_projection {tr}
    (entry : EntrySet.RISCV64.Entry p m base)
    (run : EntrySet.RISCV64.Completed base m n tr)
    (view : VirtualState layout m s) : Projected layout p.ordinary m n s := by
  have frame := (EntrySet.RISCV64.byte_result_universal entry _root_.RISCV64.discv5_copy.equal run).2.1
  have kept := frame.stable.1
  have sys : SystemRegistersAgree m n := by
    intro r outside
    apply kept.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project view run.2 (fun r _ => frame.present r)
    (kept.registers _ rfl) (kept.registers _ rfl) sys frame.stable.2
    ⟨kept.effects,kept.tags,kept.choices,kept.cycles⟩

theorem endpoint_projection {tr}
    (entry : SetEndpoint.RISCV64.Entry p m base)
    (run : SetEndpoint.RISCV64.Completed p base m n tr)
    (view : VirtualState layout m s) : Projected layout p.ordinary m n s := by
  have frame := (SetEndpoint.RISCV64.completed_reference entry run).2.1
  have kept := frame.stable.1
  have sys : SystemRegistersAgree m n := by
    intro r outside
    apply kept.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project view run.2 (fun r _ => frame.present r)
    (kept.registers _ rfl) (kept.registers _ rfl) sys frame.stable.2
    ⟨kept.effects,kept.tags,kept.choices,kept.cycles⟩

theorem emit_projection {actual tr}
    (entry : EmitRecord.RISCV64.Entry p actual m base)
    (run : EmitRecord.RISCV64.Completed base m n tr)
    (view : VirtualState layout m s) : Projected layout p.ordinary m n s := by
  have frame := (EmitRecord.RISCV64.execution_facts _root_.RISCV64.discv5_action.equal
    _root_.RISCV64.discv5_copy.equal entry run).1.frame
  have kept := frame.stable.1
  have sys : SystemRegistersAgree m n := by
    intro r outside
    apply kept.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project view run.returned frame.present
    (kept.registers _ rfl) (kept.registers _ rfl) sys frame.stable.2
    ⟨kept.effects,kept.tags,kept.choices,kept.cycles⟩

end Discv5.RecordChange.RISCV64
