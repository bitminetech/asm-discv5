import ImportedProofs.Discv5NodesPack.RISCV64Permit

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

/-- Keep the child's delivery witness, binding the actual invocation
    and trace to the nested send, even for a skipped enqueue. -/
def Delivery (base : Address) (r : Request)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (NodesSend.loan l code)))
    (initial v : Machine) (e : NodesSend.RISCV64.Trace) :=
    SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
      ∃ m z, NodesSend.RISCV64.Selected p base r initial r.records.length m ∧
        Reply.RISCV64.Entry (NodesSend.RISCV64.childPC base .reply) (NodesSend.response r) c (NodesSend.RISCV64.replyCall m base l.scratch.base (NodesSend.atField l (NodesSend.response r).payload.length)) ∧
        Reply.RISCV64.Execution (NodesSend.RISCV64.childPC base .reply) c (NodesSend.RISCV64.replyCall m base l.scratch.base (NodesSend.atField l (NodesSend.response r).payload.length)) e.reply z ∧ v.mem = z.mem ∧
        ∃ u' y', Reply.RISCV64.Path (NodesSend.RISCV64.childPC base .reply) c (NodesSend.RISCV64.replyCall m base l.scratch.base (NodesSend.atField l (NodesSend.response r).payload.length)) e.reply u' y' z ∧
        SendMessage.RISCV64.Recorded c (Reply.RISCV64.sendCall u' (NodesSend.RISCV64.childPC base .reply) l.scratch.base) (SendMessage.RISCV64.labels c.base l (Reply.RISCV64.sendCall u' (NodesSend.RISCV64.childPC base .reply) l.scratch.base) i) e.reply.send

inductive ChildSafety (base : Address) (c : Driver p l code R I) :
    NodesPack.Op → Machine → Event → Machine → Prop where
  | localOps {s t xs part} : ChildSafety base c (.localOps part) s (.body xs) t
  | inspect {s t u v j rec ok xs ys zs}
      (en : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p u) u)
      (run : Discv5.Requirements.ResultRecord.RISCV64.Completed u v ys)
      (protectedReads : NodesSend.RISCV64.RecordSafe p l code u ys) :
      ChildSafety base c (.read j rec ok) s (.inspect xs ys zs) t
  | send {s u t n g xs ys}
      (en : NodesSend.RISCV64.Entry (childPC base .send) g (c n) u)
      (run : NodesSend.RISCV64.Execution (childPC base .send) (c n) u ys t)
      (safe : NodesSend.RISCV64.Protected (childPC base .send) g (c n) u t ys)
      (isolated : NodesSend.RISCV64.RaceFree (childPC base .send) g (c n) u t ys)
      (recorded : Delivery (childPC base .send) g (c n) u t ys) :
      ChildSafety base c (.emit n g) s (.send xs ys) t

theorem children (o : Start p base l I R flag code initial) {op event} (run : Audit base c initial op s event t) :
    ChildSafety base c op s event t := by
  cases run with
  | body => exact .localOps
  | inspect _ _ args en _ _ text body => exact .inspect en body (safe_record o args en text body)
  | @send _ u _ n g ys _ en _ _ body =>
    exact .send en body
      (links.send.memorySafety.2 p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en _ _ body)
      (links.send.concurrency p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en _ _ body)
      (links.send.effects p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en _ _ body)

end Discv5.NodesPack.RISCV64
