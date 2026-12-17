import ImportedProofs.Discv5NodesPack.RISCV64Record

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

inductive Audit (base : Address) (c : Driver p l code R I) (initial : Machine) :
    NodesPack.Op → Machine → Event → Machine → Prop where
  | body {s t part} (same : Unchanged l (ramView p s) (ramView p t)) :
      Audit base c initial (.localOps part) s (.body (localTrace base initial part)) t
  | inspect {s u v t j rec accept ys} (fit : j < 16)
      (same : Unchanged l (ramView p s) (ramView p t))
      (args : RecordArgs p l rec u)
      (entry : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p u) u)
      (target : u.regs.get? .PC = some (childPC base .record))
      (link : Discv5.Model.ResultRecord.RISCV64.link u = sitePC base 31)
      (text : ∀ q, (Discv5.Requirements.ResultRecord.RISCV64.codeExtent u).Contains q → code q)
      (record : Discv5.Requirements.ResultRecord.RISCV64.Completed u v ys) :
      Audit base c initial (.read j rec accept) s
        (.inspect (recordTrace base l j) ys (continueTrace base accept)) t
  | send {s u t n g ys} (same : Unchanged l (ramView p s) (ramView p u))
      (entry : NodesSend.RISCV64.Entry (childPC base .send) g (c n) u)
      (target : u.regs.get? .PC = some (childPC base .send))
      (frame : stackPointer u = level l)
      (child : NodesSend.RISCV64.Execution (childPC base .send) (c n) u ys t) :
      Audit base c initial (.emit n g) s (.send (emitTrace base) ys) t

variable {c : Driver p l code R I}

theorem local_step {part : Local} {post : Machine → Prop}
    (path : BodyReplay base (link initial) s (localTrace base initial part) t)
    (same : Unchanged l (ramView p s) (ramView p t)) (done : post t) :
    Total (Step base c initial) (Audit base c initial) (.localOps part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body same) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.NodesPack.RISCV64
