import ImportedProofs.Discv5LookupStart.RISCV64Entry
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

theorem insert_return {ys : List CandidateInsert.RISCV64.Access}
    (entry : CandidateInsert.RISCV64.Entry p s base)
    (run : CandidateInsert.RISCV64.Completed base s t ys) : Returned s t := by
  obtain ⟨pc,sp,saved⟩ := RISCV64.discv5_candidate_insert.equal.abi p s base t ys entry run
  have frame := (CandidateInsert.RISCV64.checked_universal_trace_granted entry run.1 run.2).2.1
  exact ⟨pc,sp,saved,Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)⟩

end Discv5.LookupStart.RISCV64
