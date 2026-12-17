import ImportedProofs.Discv5RequestEnd.X86_64Launch
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {feed : LookupAdvance.Input} {u : Cpu} {c : LookupAdvance.X86_64.Driver l feed book d (borrow l code) u}

theorem launch_post {xs : List Store} {ys : List LookupAdvance.X86_64.Event} (parent : Located l code initial (lookupArea l feed.lookup).base (sitePC initial.rip 57) s)
    (call : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 60))
    (data : Launch l feed book d code (byteView s.mem))
    (frame : Writes l (byteView initial.mem) (byteView s.mem) xs)
    (entry : LookupAdvance.X86_64.Boundary auth c) (run : LookupAdvance.X86_64.Execution c ys t) :
    Pinned l code initial (sitePC initial.rip 60) t ∧ Outcome l book d code (byteView initial.mem) (byteView t.mem) ⟨xs,some feed⟩ := by
  have value := (X86_64.discv5_lookup_advance.equal.reference l feed book d (borrow l code) u auth c entry _ _ run).1
  have abi := X86_64.discv5_lookup_advance.equal.abi l feed book d (borrow l code) u auth c entry _ _ run
  have text := (entry.env.complete.2 _ _ run).2.2.2
  exact ⟨(call.resume abi text).pins parent.toPinned,
    .advanced (frame.keep call.setup.same) (data.keep call.setup.same) value⟩

end Discv5.RequestEnd.X86_64
