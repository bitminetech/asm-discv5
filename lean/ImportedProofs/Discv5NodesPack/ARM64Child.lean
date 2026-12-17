import ImportedProofs.Discv5NodesPack.ARM64Permit

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

/-- Keep the child's delivery witness, binding the actual invocation
    and trace to the nested send, even for a skipped enqueue. -/
def Delivery (r : Request)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (NodesSend.loan l code)))
    (initial v : State) (e : NodesSend.ARM64.Trace) :=
    SendMessage.Accounted l i initial.mem v.mem ∧
      ∃ m z, NodesSend.ARM64.Selected r initial r.records.length m ∧
        Reply.ARM64.Entry (NodesSend.response r) c (NodesSend.ARM64.replyCall initial.pc m) ∧
        Reply.ARM64.Execution c (NodesSend.ARM64.replyCall initial.pc m) e.reply z ∧ v.mem = z.mem ∧
        ∃ u' y', Reply.ARM64.Path c (NodesSend.ARM64.replyCall initial.pc m) e.reply u' y' z ∧
        SendMessage.ARM64.Recorded c (Reply.ARM64.sendCall (NodesSend.ARM64.replyCall initial.pc m).pc u') (SendMessage.ARM64.labels (Reply.ARM64.sendCall (NodesSend.ARM64.replyCall initial.pc m).pc u').pc l (Reply.ARM64.sendCall (NodesSend.ARM64.replyCall initial.pc m).pc u') i) e.reply.send

inductive ChildSafety (c : Driver l code R I) :
    NodesPack.Op → State → Event → State → Prop where
  | localOps {s t xs part} : ChildSafety c (.localOps part) s (.body xs) t
  | inspect {s t u v j rec ok xs ys zs}
      (en : Discv5.Requirements.ResultRecord.ARM64.Entry u)
      (run : Discv5.Requirements.ResultRecord.ARM64.Completed u v ys)
      (protectedReads : NodesSend.ARM64.RecordSafe l code u ys) :
      ChildSafety c (.read j rec ok) s (.inspect xs ys zs) t
  | send {s u t n g xs ys}
      (en : NodesSend.ARM64.Entry g (c n) u)
      (run : NodesSend.ARM64.Execution (c n) u ys t)
      (safe : NodesSend.ARM64.Protected g (c n) u t ys)
      (isolated : NodesSend.ARM64.RaceFree g (c n) u t ys)
      (recorded : Delivery g (c n) u t ys) :
      ChildSafety c (.emit n g) s (.send xs ys) t

theorem children (o : Start l I R flag code initial) {op event} (run : Audit c initial op s event t) :
    ChildSafety c op s event t := by
  cases run with
  | body => exact .localOps
  | inspect _ _ args en _ _ text body => exact .inspect en body (safe_record o args en text body)
  | @send _ u _ n g ys _ en _ _ body =>
    exact .send en body
      (links.send.memorySafety.2 l (feed I R n) g (loan l code) (c n) u en _ _ body)
      (links.send.concurrency l (feed I R n) g (loan l code) (c n) u en _ _ body)
      (links.send.effects l (feed I R n) g (loan l code) (c n) u en _ _ body)

end Discv5.NodesPack.ARM64
