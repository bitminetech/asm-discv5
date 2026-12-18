import ImportedProofs.Discv5HandleMessage.ARM64Copy
import ImportedProofs.Discv5HandleMessage.Nodes
import ImportedProofs.Discv5RLPDecode.Bridge
import RlpProofs.ARM64.DecodeEqual
import Equal.Discv5CopyARM64
import Equal.Discv5MsgFieldARM64
import Equal.Discv5OnPingARM64
import Equal.Discv5OnPongARM64
import Equal.Discv5OnFindNodeARM64
import Equal.Discv5OnNodesARM64
import Equal.Discv5OnTalkReqARM64

namespace Discv5.HandleMessage.ARM64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

/-- Both byte copies use the same core callee. The decoder is an imported
    implementation with a separately checked call relocation. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.ARM64.requirements
  field : Requirements.MsgField.ARM64.Expected
  ping : Equal OnPing.ARM64.requirements
  pong : Equal OnPong.ARM64.requirements
  findNode : Equal OnFindNode.ARM64.requirements
  nodes : Equal OnNodes.ARM64.requirements
  talk : Equal OnTalkReq.ARM64.requirements
  decode : RLPDecode.Equal Rlp.ARM64.target
  calls : ∀ site : Site, linkedCall site = true

theorem links : Links :=
  ⟨ARM64.discv5_copy.equal,
   ARM64.discv5_msg_field.equal,
   ARM64.discv5_on_ping.equal,
   ARM64.discv5_on_pong.equal,
   ARM64.discv5_on_findnode.equal,
   ARM64.discv5_on_nodes.equal,
   ARM64.discv5_on_talkreq.equal,
   RLPDecode.of_supplier Rlp.ARM64.rlp_decode.equal,
   every_call_linked⟩

end Discv5.HandleMessage.ARM64
