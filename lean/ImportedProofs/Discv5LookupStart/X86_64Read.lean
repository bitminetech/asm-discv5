import ImportedProofs.Discv5LookupStart.Material
import Proofs.Discv5LookupStartX86_64FullExit
import Equal.Discv5LookupAdvanceX86_64
import Equal.Discv5CandidateInsertX86_64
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

theorem id_read : CandidateInsert.X86_64.identifier s.mem q = value (byteView s.mem) q := by
  rfl

theorem node_read : CandidateInsert.X86_64.readNode s.mem q = LookupStart.record (byteView s.mem) q := by
  rw [CandidateInsert.X86_64.readNode,LookupStart.record,id_read]
  rfl

theorem active_read (loc : CandidateInsert.X86_64.lookup s = (lookupArea l k).base) :
    CandidateInsert.X86_64.active s t = contents l k (byteView t.mem) := by
  unfold CandidateInsert.X86_64.active contents
  refine congrArg₂ (@List.map Nat Candidate) ?_ (congrArg List.range ?_)
  · funext j
    change (⟨CandidateInsert.X86_64.readNode t.mem (CandidateInsert.X86_64.slot s j),
      t.mem.readSize .q (CandidateInsert.X86_64.slot s j + 104)⟩ : Candidate) = _
    rw [node_read,candidate,slotBase,CandidateInsert.X86_64.slot,loc,byteView_read64]
  · rw [CandidateInsert.X86_64.countAddress,loc,byteView_read64]
    rfl

end Discv5.LookupStart.X86_64
