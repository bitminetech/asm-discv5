import ImportedProofs.Secp256k1Sign.StepDispatchData
import ImportedProofs.Secp256k1Sign.StepRoutedX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open EthLibPacket.Networking.Discv5 (NodeId)

variable {s t : Cpu} {b : Stream} {p n : Nat} {es : List Event} {e : Event}
  {base : Word} {l : LinkLayout}

theorem Routed.reference (h : Routed base s t)
    (cur : Cursor s.mem.read (position s) (limit s) b p n (e :: es)) (node : NodeId)
    (apart : ∀ j < n, ∀ k < 8, position s + BitVec.ofNat 64 j ≠ s.regs.rsp + 16 + BitVec.ofNat 64 k) :
    DispatchData t.mem.read node b p n e es (position s) (limit t) (position t) t.rip t.regs.rsi base site 610 := by
  rw [h.stop]
  refine cur.dispatch_data (qword_view _ _ _) node site 610 ?_ h.cursor h.pc h.event
  intro j hj
  rw [h.memory]
  exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (apart j hj)

def dispatchOps (s : Cpu) := issue ++ decisions (kindWord s)

theorem dispatch_effect (l : LinkLayout) (pc : s.rip = base+616)
    (live : s.ms = none) (size : SlotApart s (position s)) (kind : SlotApart s (position s+8))
    (safe : ChoiceTargets base) :
    Fragment l base s (dispatchOps s) ∧ Routed base s (execute (dispatchOps s) s) := by
  have h := issue_effect s base pc live size kind
  obtain ⟨path,r⟩ := h.select l safe
  refine ⟨(issue_fragment l pc).append path,?_⟩
  rw [dispatchOps,execute_append]
  exact r

end Discv5.Step.X86_64
