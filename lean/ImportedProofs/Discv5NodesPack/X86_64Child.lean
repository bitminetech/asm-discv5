import ImportedProofs.Discv5NodesPack.X86_64Permit

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

/-- Keep the child's delivery witness, binding the actual invocation
    and trace to the nested send, even for a skipped enqueue. -/
def Delivery (auth : MsgFinish.X86_64.Authority) (r : Request)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (NodesSend.loan l code)))
    (initial v : Cpu) (e : NodesSend.X86_64.Trace) :=
    SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
      ∃ m z, NodesSend.X86_64.Selected r initial r.records.length m ∧
        Reply.X86_64.Entry auth (NodesSend.response r) c (NodesSend.X86_64.replyCall initial.rip m) ∧
        Reply.X86_64.Execution c (NodesSend.X86_64.replyCall initial.rip m) e.reply z ∧ v.mem = z.mem ∧
        ∃ u' y', Reply.X86_64.Path c (NodesSend.X86_64.replyCall initial.rip m) e.reply u' y' z ∧
        SendMessage.X86_64.Recorded c (Reply.X86_64.sendCall (NodesSend.X86_64.replyCall initial.rip m).rip u') (SendMessage.X86_64.labels (Reply.X86_64.sendCall (NodesSend.X86_64.replyCall initial.rip m).rip u').rip l (Reply.X86_64.sendCall (NodesSend.X86_64.replyCall initial.rip m).rip u') i) e.reply.send

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) :
    NodesPack.Op → Cpu → Event → Cpu → Prop where
  | localOps {s t xs part} : ChildSafety auth c (.localOps part) s (.body xs) t
  | inspect {s t u v j rec ok xs ys zs}
      (en : Discv5.Requirements.ResultRecord.X86_64.Entry (NodesSend.X86_64.recordAuthority auth) u)
      (run : Discv5.Requirements.ResultRecord.X86_64.Completed u v ys)
      (protectedReads : NodesSend.X86_64.RecordSafe auth l code u ys) :
      ChildSafety auth c (.read j rec ok) s (.inspect xs ys zs) t
  | send {s u t n g xs ys}
      (en : NodesSend.X86_64.Entry auth g (c n) u)
      (run : NodesSend.X86_64.Execution (c n) u ys t)
      (safe : NodesSend.X86_64.Protected auth g (c n) u t ys)
      (isolated : NodesSend.X86_64.RaceFree auth g (c n) u t ys)
      (recorded : Delivery auth g (c n) u t ys) :
      ChildSafety auth c (.emit n g) s (.send xs ys) t

theorem children (o : Start l I R flag code initial) {op event} (run : Audit auth c initial op s event t) :
    ChildSafety auth c op s event t := by
  cases run with
  | body => exact .localOps
  | inspect _ _ args en _ _ text body => exact .inspect en body (safe_record o args en text body)
  | @send _ u _ n g ys _ en _ _ body =>
    exact .send en body
      (links.send.memorySafety.2 auth l (feed I R n) g (loan l code) (c n) u en _ _ body)
      (links.send.concurrency auth l (feed I R n) g (loan l code) (c n) u en _ _ body)
      (links.send.effects auth l (feed I R n) g (loan l code) (c n) u en _ _ body)

end Discv5.NodesPack.X86_64
