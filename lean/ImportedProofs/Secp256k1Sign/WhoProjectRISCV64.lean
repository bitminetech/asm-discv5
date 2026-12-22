import ImportedProofs.Secp256k1Sign.WhoCounterRISCV64
import Proofs.Discv5StoreBERISCV64Presence

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.SendMessage.RISCV64 (PrefixEffect)
open Discv5.PacketEncode.RISCV64 (seqPlacement)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (Projected project)

set_option maxHeartbeats 3900000
set_option maxRecDepth 42000

theorem counter_projection {p : Placement} {m n : RegisterMachine} {s : CPU} {layout base tr}
    (v : VirtualState layout m s) (run : PrefixEffect (seqPlacement p) base m n tr) :
    Projected layout p.ordinary m n s := by
  have kept := run.keep
  have system : SystemRegistersAgree m n := by
    intro r outside
    apply kept.protectedRegisters
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project v run.run.returns (fun r _ => Discv5.RISCV64.RegistersPresent.store run.entry run.run r)
    (kept.protectedRegisters _ rfl) (kept.protectedRegisters _ rfl) system
    run.ram ⟨kept.effects,kept.tags,kept.choice,kept.counter⟩

end Discv5.OnWhoareyou.RISCV64
