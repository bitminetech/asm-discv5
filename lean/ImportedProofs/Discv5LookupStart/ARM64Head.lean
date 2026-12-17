import ImportedProofs.Discv5LookupStart.ARM64Guard
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem Start.head (o : Start l i book d code initial) :
    Search l code initial 0 (sitePC initial.pc 16) (boot initial l) := by
  have sp := (setup_cursor initial).2.1
  exact ⟨⟨rfl,sp.trans o.sp,o.work,rfl,o.entry.running,fun _ _ => rfl,rfl⟩,rfl,rfl⟩

end Discv5.LookupStart.ARM64
