import ImportedProofs.Secp256k1Sign.StepRoundRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Discv5.RecordChange.RISCV64 (project Projected)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open OwnedKey.RISCV64 (Entry Completed)
open Discv5.Bucket.RISCV64 (Placement)

theorem key_projection {m out : RegisterMachine} {p : Placement} {base : Word}
    {layout : TranslatedMemory} {s : CPU} {tr : List OwnedKey.RISCV64.Access}
    (v : VirtualState layout m s) (e : Entry p m base) (done : Completed base m out tr) :
    Projected layout p.ordinary m out s := by
  have frame := (OwnedKey.RISCV64.verified_completed _root_.RISCV64.discv5_equal.equal e done).1.frame
  have k := frame.stable.1
  have system : SystemRegistersAgree m out := by
    intro r outside
    apply k.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project v done.2 (fun r _ => frame.present r) (k.registers _ rfl) (k.registers _ rfl)
    system frame.stable.2 ⟨k.effects,k.tags,k.nondeterminism,k.cycles⟩

end Discv5.Step.RISCV64
