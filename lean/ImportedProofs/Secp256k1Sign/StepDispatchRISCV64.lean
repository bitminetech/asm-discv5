import ImportedProofs.Secp256k1Sign.StepDispatchData
import ImportedProofs.Secp256k1Sign.StepRoutedRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open EthLibPacket.Networking.Discv5 (NodeId)

variable {s t : CPU} {b : Stream} {p n : Nat} {es : List Event} {e : Event}
  {base : Word} {l : LinkLayout}

theorem Routed.reference (h : Routed base s t)
    (cur : Cursor s.mem.read8 (s.reg 22) (s.reg 23) b p n (e :: es)) (node : NodeId) :
    DispatchData t.mem.read8 node b p n e es (s.reg 22) (t.reg 23) (t.reg 22) t.pc (t.reg 11) base site 444 := by
  rw [h.stop]
  refine cur.dispatch_data (word_view _ _ _) node site 444 ?_ h.cursor h.pc h.event
  intro j hj
  rw [h.memory]


def dispatchOps (s : CPU) := (issue.map ordinary) ++ decisions (kindWord s)

theorem dispatch_effect (l : LinkLayout) (pc : s.pc = base+448) :
    Fragment l base s (dispatchOps s) ∧ Routed base s (execute (dispatchOps s) s) := by
  have h := issue_effect s base pc
  obtain ⟨path,r⟩ := h.select l
  refine ⟨(issue_fragment l pc).append path,?_⟩
  rw [dispatchOps,run_append]
  exact r

end Discv5.Step.RISCV64
