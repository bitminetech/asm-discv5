import ImportedProofs.Discv5LookupStart.Result
import ImportedProofs.Discv5LookupStart.RISCV64Launch
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Machine} {c : LookupAdvance.RISCV64.Driver p (childPC base .lookup_advance) l (lookup i k) (recipients i book d) d (borrow l code) u}

theorem launch_post {ys : List LookupAdvance.RISCV64.Event} (parent : Selected p base l code initial k (sitePC base 55) s)
    (call : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 58))
    (data : Scanned l i book d (reserve l code) k NodeFind.slotCount (ramView p s))
    (frame : Mutation l (lookupArea l k) (ramView p initial) (ramView p s))
    (entry : LookupAdvance.RISCV64.Boundary c) (run : LookupAdvance.RISCV64.Execution c ys t) :
    Pinned p base l code initial (sitePC base 58) t ∧ Outcome l i book d code (ramView p initial) (ramView p t) (reference i) := by
  have value := (RISCV64.discv5_lookup_advance.equal.reference p (childPC base .lookup_advance) l (lookup i k) (recipients i book d) d (borrow l code) u c entry _ _ run).1
  have abi := RISCV64.discv5_lookup_advance.equal.abi p (childPC base .lookup_advance) l (lookup i k) (recipients i book d) d (borrow l code) u c entry _ _ run
  have text := (entry.env.complete.2 _ _ run).2.2.2
  have change : Mutation l (lookupArea l k) (ramView p initial) (ramView p u) :=
    fun q hit miss => (call.setup.same q hit).trans (frame q hit miss)
  rw [reference,data.hit]
  exact ⟨(call.resume abi text).pins parent.toPinned,.started change (call.setup.scanned data) value⟩

end Discv5.LookupStart.RISCV64
