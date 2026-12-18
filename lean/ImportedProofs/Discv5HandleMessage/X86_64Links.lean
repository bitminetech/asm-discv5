import ImportedProofs.Discv5HandleMessage.X86_64Copy
import ImportedProofs.Discv5HandleMessage.Nodes
import ImportedProofs.Discv5RLPDecode.X86ABI
import Equal.Discv5CopyX86_64
import Equal.Discv5MsgFieldX86_64
import Equal.Discv5OnPingX86_64
import Equal.Discv5OnPongX86_64
import Equal.Discv5OnFindNodeX86_64
import Equal.Discv5OnNodesX86_64
import Equal.Discv5OnTalkReqX86_64

namespace Discv5.HandleMessage.X86_64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

/-- Both byte copies use the same core callee. The decoder is an imported
    implementation with a separately checked call relocation. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.X86_64.requirements
  field : Requirements.MsgField.X86_64.Expected
  ping : Equal OnPing.X86_64.requirements
  pong : Equal OnPong.X86_64.requirements
  findNode : Equal OnFindNode.X86_64.requirements
  nodes : Equal OnNodes.X86_64.requirements
  talk : Equal OnTalkReq.X86_64.requirements
  decode : RLPDecode.Equal RLPDecode.X86.target
  calls : ∀ site : Site, callSiteMatches site = true

theorem links : Links :=
  ⟨X86_64.discv5_copy.equal,
   X86_64.discv5_msg_field.equal,
   X86_64.discv5_on_ping.equal,
   X86_64.discv5_on_pong.equal,
   X86_64.discv5_on_findnode.equal,
   X86_64.discv5_on_nodes.equal,
   X86_64.discv5_on_talkreq.equal,
   RLPDecode.X86.equal,
   every_call_site_exact⟩

end Discv5.HandleMessage.X86_64
