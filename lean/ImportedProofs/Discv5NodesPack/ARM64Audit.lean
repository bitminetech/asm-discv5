import ImportedProofs.Discv5NodesPack.ARM64Record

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

inductive Audit (c : Driver l code R I) (initial : State) :
    NodesPack.Op → State → Event → State → Prop where
  | body {s t part} (same : Unchanged l s.mem t.mem) :
      Audit c initial (.localOps part) s (.body (localTrace initial part)) t
  | inspect {s u v t j rec accept ys} (fit : j < 16)
      (same : Unchanged l s.mem t.mem)
      (args : RecordArgs l rec u)
      (entry : Discv5.Requirements.ResultRecord.ARM64.Entry u)
      (target : u.pc = childPC initial.pc .record)
      (link : Discv5.Model.ResultRecord.ARM64.link u = sitePC initial.pc 22)
      (text : ∀ q, (Discv5.Requirements.ResultRecord.ARM64.codeExtent u).Contains q → code q)
      (record : Discv5.Requirements.ResultRecord.ARM64.Completed u v ys) :
      Audit c initial (.read j rec accept) s
        (.inspect (recordTrace initial l j) ys (continueTrace initial accept)) t
  | send {s u t n g ys} (same : Unchanged l s.mem u.mem)
      (entry : NodesSend.ARM64.Entry g (c n) u)
      (target : u.pc = childPC initial.pc .send)
      (frame : u.sp = level l)
      (child : NodesSend.ARM64.Execution (c n) u ys t) :
      Audit c initial (.emit n g) s (.send (emitTrace initial) ys) t

variable {c : Driver l code R I}

theorem local_step {part : Local} {post : State → Prop}
    (path : Replay initial.pc (continuation initial) s (localTrace initial part) t)
    (same : Unchanged l s.mem t.mem) (done : post t) :
    Total (Step c initial) (Audit c initial) (.localOps part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body same) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.NodesPack.ARM64
