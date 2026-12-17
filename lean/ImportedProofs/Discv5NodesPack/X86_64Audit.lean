import ImportedProofs.Discv5NodesPack.X86_64Record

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

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) :
    NodesPack.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (same : Unchanged l (byteView s.mem) (byteView t.mem)) :
      Audit auth c initial (.localOps part) s (.body (localTrace initial part)) t
  | inspect {s u v t j rec accept ys} (fit : j < 16)
      (same : Unchanged l (byteView s.mem) (byteView t.mem))
      (args : RecordArgs l rec u)
      (entry : Discv5.Requirements.ResultRecord.X86_64.Entry (NodesSend.X86_64.recordAuthority auth) u)
      (target : u.rip = childPC initial.rip .record)
      (link : Discv5.Model.ResultRecord.X86_64.link u = sitePC initial.rip 20)
      (text : ∀ q, (Discv5.Requirements.ResultRecord.X86_64.codeExtent u).Contains q → code q)
      (record : Discv5.Requirements.ResultRecord.X86_64.Completed u v ys) :
      Audit auth c initial (.read j rec accept) s
        (.inspect (recordTrace initial l j) ys (continueTrace initial accept)) t
  | send {s u t n g ys} (same : Unchanged l (byteView s.mem) (byteView u.mem))
      (entry : NodesSend.X86_64.Entry auth g (c n) u)
      (target : u.rip = childPC initial.rip .send)
      (frame : u.regs.rsp = level l)
      (child : NodesSend.X86_64.Execution (c n) u ys t) :
      Audit auth c initial (.emit n g) s (.send (emitTrace initial) ys) t

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

theorem local_step {part : Local} {post : Cpu → Prop}
    (path : Replay initial.rip (continuation initial) s (localTrace initial part) t)
    (same : Unchanged l (byteView s.mem) (byteView t.mem)) (done : post t) :
    Total (Step c initial) (Audit auth c initial) (.localOps part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body same) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.NodesPack.X86_64
