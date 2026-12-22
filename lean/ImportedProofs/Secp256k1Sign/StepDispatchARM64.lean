import ImportedProofs.Secp256k1Sign.StepDispatchData
import ImportedProofs.Secp256k1Sign.StepRoutedARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open EthLibPacket.Networking.Discv5 (NodeId)

variable {s t : State} {b : Stream} {p n : Nat} {es : List Event} {e : Event}
  {base : Word} {l : LinkLayout}

theorem Routed.reference (h : Routed base s t)
    (cur : Cursor s.mem.read8 (position s) (limit s) b p n (e :: es)) (node : NodeId) :
    DispatchData t.mem.read8 node b p n e es (position s) (limit t) (position t) t.pc (t.readReg64 .x1) base site 560 := by
  rw [h.stop]
  refine cur.dispatch_data (word_view _ _ _) node site 560 ?_ h.cursor h.pc h.event
  intro j hj
  rw [h.memory]


def dispatchOps (s : State) := issue ++ decisions (kindWord s)

theorem dispatch_effect (l : LinkLayout) (pc : s.pc = base+568)
    (size : s.mem.canRead (position s) 8 = true)
    (kind : s.mem.canRead (position s+8) 8 = true) :
    Fragment l base s (dispatchOps s) ∧ Routed base s (runDecoded (dispatchOps s) s) := by
  have h := issue_effect s base pc size kind
  obtain ⟨path,r⟩ := h.select l
  refine ⟨(issue_fragment l pc).append path,?_⟩
  rw [dispatchOps,run_append]
  exact r

end Discv5.Step.ARM64
