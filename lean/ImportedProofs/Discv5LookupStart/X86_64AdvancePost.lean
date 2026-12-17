import ImportedProofs.Discv5LookupStart.Result
import ImportedProofs.Discv5LookupStart.X86_64Launch
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Cpu} {c : LookupAdvance.X86_64.Driver l (lookup i k) (recipients i book d) d (borrow l code) u}

theorem launch_post {ys : List LookupAdvance.X86_64.Event} (parent : Selected l code initial k (sitePC initial.rip 42) s)
    (call : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 45))
    (data : Scanned l i book d (reserve l code) k NodeFind.slotCount (byteView s.mem))
    (frame : Mutation l (lookupArea l k) (byteView initial.mem) (byteView s.mem))
    (entry : LookupAdvance.X86_64.Boundary auth c) (run : LookupAdvance.X86_64.Execution c ys t) :
    Pinned l code initial (sitePC initial.rip 45) t ∧ Outcome l i book d code (byteView initial.mem) (byteView t.mem) (reference i) := by
  have value := (X86_64.discv5_lookup_advance.equal.reference l (lookup i k) (recipients i book d) d (borrow l code) u auth c entry _ _ run).1
  have abi := X86_64.discv5_lookup_advance.equal.abi l (lookup i k) (recipients i book d) d (borrow l code) u auth c entry _ _ run
  have text := (entry.env.complete.2 _ _ run).2.2.2
  have change : Mutation l (lookupArea l k) (byteView initial.mem) (byteView u.mem) :=
    fun q hit miss => (call.setup.same q hit).trans (frame q hit miss)
  rw [reference,data.hit]
  exact ⟨(call.resume abi text).pins parent.toPinned,.started change (call.setup.scanned data) value⟩

end Discv5.LookupStart.X86_64
