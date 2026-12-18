import ImportedProofs.Discv5HandleMessage.RISCV64Copy
import ImportedProofs.Discv5HandleMessage.Nodes
import ImportedProofs.Discv5RLPDecode.RISCV64
import Equal.Discv5CopyRISCV64
import Equal.Discv5MsgFieldRISCV64
import Equal.Discv5OnPingRISCV64
import Equal.Discv5OnPongRISCV64
import Equal.Discv5OnFindNodeRISCV64
import Equal.Discv5OnNodesRISCV64
import Equal.Discv5OnTalkReqRISCV64

namespace Discv5.HandleMessage.RISCV64
open Discv5.Baseline
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (Addr)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

/-- Both byte copies use the same core callee. The decoder is an imported
    implementation with a separately checked call relocation. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.RISCV64.requirements
  field : Requirements.MsgField.RISCV64.Expected
  ping : Equal OnPing.RISCV64.requirements
  pong : Equal OnPong.RISCV64.requirements
  findNode : Equal OnFindNode.RISCV64.requirements
  nodes : Equal OnNodes.RISCV64.requirements
  talk : Equal OnTalkReq.RISCV64.requirements
  decode : ∀ {i : RLPDecode.Invocation} {p a s} {m : RegisterMachine}
    {layout : TranslatedMemory} {ordinary : Addr → Prop},
    RLPDecode.RISCV64User.Callable (i := i) (p := p) (a := a) (s := s) (m := m)
      (layout := layout) (ordinary := ordinary)
  calls : ∀ site ∈ sites, callSiteMatches site = true

theorem links : Links :=
  ⟨RISCV64.discv5_copy.equal,
   RISCV64.discv5_msg_field.equal,
   RISCV64.discv5_on_ping.equal,
   RISCV64.discv5_on_pong.equal,
   RISCV64.discv5_on_findnode.equal,
   RISCV64.discv5_on_nodes.equal,
   RISCV64.discv5_on_talkreq.equal,
   @RLPDecode.RISCV64User.rlp_decode_equal,
   fun _ h => every_call_site_exact h⟩

end Discv5.HandleMessage.RISCV64
