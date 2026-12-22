import ImportedProofs.Secp256k1Sign.StepLoopFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open EthLibPacket.Networking.Discv5 (NodeId)

variable {s t : CPU} {b : Stream} {p n : Nat} {es : List Event} {e : Event}
  {base : Word} {l : LinkLayout}

open Discv5.LogDistance.RISCV64 (Site)

theorem dispatch_fetch (pc : s.pc = base+448)
    (cur : Cursor s.mem.read8 (s.reg 22) (s.reg 23) b p n (e :: es)) (node : NodeId)
    (code : Installed l base s) (data : Ready (dispatchOps s) s) :
    let ops := dispatchOps s
    let t := execute ops s
    Run l base s ops t ∧ Installed l base t ∧
    (∃ block : List Site, block.length = ops.length ∧ LogicalLocalPath l base s block t) ∧
    Routed base s t ∧
    DispatchData t.mem.read8 node b p n e es (s.reg 22) (t.reg 23) (t.reg 22) t.pc (t.reg 11) base site 444 := by
  intro ops t
  obtain ⟨f,h⟩ := dispatch_effect l pc
  have run : Run l base s ops t := ⟨code,f,rfl⟩
  obtain ⟨tr,loaded⟩ := run.replay data
  exact ⟨run,loaded,tr,h,h.reference cur node⟩

end Discv5.Step.RISCV64
