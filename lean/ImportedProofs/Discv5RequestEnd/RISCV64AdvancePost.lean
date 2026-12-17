import ImportedProofs.Discv5RequestEnd.RISCV64Launch
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {feed : LookupAdvance.Input} {u : Machine} {c : LookupAdvance.RISCV64.Driver p (childPC base .lookup_advance) l feed book d (borrow l code) u}

theorem launch_post {xs : List Store} {ys : List LookupAdvance.RISCV64.Event} (parent : Located p base l code initial (lookupArea l feed.lookup).base (sitePC base 65) s)
    (call : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68))
    (data : Launch l feed book d code (ramView p s))
    (frame : Writes l (ramView p initial) (ramView p s) xs)
    (entry : LookupAdvance.RISCV64.Boundary c) (run : LookupAdvance.RISCV64.Execution c ys t) :
    Pinned p base l code initial (sitePC base 68) t ∧ Outcome l book d code (ramView p initial) (ramView p t) ⟨xs,some feed⟩ := by
  have value := (RISCV64.discv5_lookup_advance.equal.reference p (childPC base .lookup_advance) l feed book d (borrow l code) u c entry _ _ run).1
  have abi := RISCV64.discv5_lookup_advance.equal.abi p (childPC base .lookup_advance) l feed book d (borrow l code) u c entry _ _ run
  have text := (entry.env.complete.2 _ _ run).2.2.2
  exact ⟨(call.resume abi text).pins parent.toPinned,
    .advanced (frame.keep call.setup.same) (data.keep call.setup.same) value⟩

end Discv5.RequestEnd.RISCV64
