import ImportedProofs.Discv5LookupStart.X86_64Entry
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

theorem insert_return {auth : CandidateInsert.X86_64.Authority} {ys : List CandidateInsert.X86_64.Access}
    (entry : CandidateInsert.X86_64.Entry auth s)
    (run : CandidateInsert.X86_64.Completed s t ys) : Returned s t := by
  obtain ⟨pc,sp,live,saved⟩ := X86_64.discv5_candidate_insert.equal.abi auth s t ys entry run
  have same := (CandidateInsert.X86_64.functional_universal entry run.1 run.2).2.2.1
  refine ⟨pc,sp,live,saved,?_⟩
  have fixed := congrArg fixedRegs same
  exact fixed

end Discv5.LookupStart.X86_64
