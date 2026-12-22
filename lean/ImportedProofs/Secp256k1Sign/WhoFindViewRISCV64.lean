import ImportedProofs.Secp256k1Sign.WhoGateRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (Projected project projection)

set_option maxHeartbeats 3400000
set_option maxRecDepth 42000

variable {a : TranslatedMemory} {p : Placement} {l : LinkLayout} {s : CPU}
    {i : Input} {m n : RegisterMachine} {xs : List RequestFind.RISCV64.Access}

theorem Launch.lookup_projection (start : Launch a p l s m i)
    (run : Lookup.Ran p (target l s.pc .findRequest) (frameSP s) (s.pc + 38) i m n xs) :
    Projected a p.ordinary m n (toLookup l s) := by
  have verified := (RequestFind.RISCV64.verified_completed _root_.RISCV64.discv5_equal.equal
    start.find run.completed).1
  have frame := verified.frame
  have kept := frame.stable.1
  have sys : SystemRegistersAgree m n := by
    intro r outside
    apply kept.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project start.view run.completed.2 (fun r _ => frame.present r)
    (kept.registers _ rfl) (kept.registers _ rfl) sys frame.stable.2
    ⟨kept.effects,kept.tags,kept.nondeterminism,kept.cycles⟩

end Discv5.OnWhoareyou.RISCV64
