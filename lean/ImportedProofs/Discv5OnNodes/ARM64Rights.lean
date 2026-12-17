import Equal.Discv5NodesRecordARM64
import ImportedProofs.Discv5OnNodes.Loans
import ImportedProofs.Discv5OnNodes.ARM64Entry

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}



variable {e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image}

structure RecordAccess (l : Layout) (code : Address → Prop) (s : State) : Prop where
  text : ∀ a, (NodesRecord.ARM64.callerCode s).Contains a → code a
  rights : VisitRights l (fun a => s.mem.canRead a 1 = true) (fun a => s.mem.canWrite a 1 = true)

theorem visit_interface (g : Bounds l code) (v : Space l d (reserve l code))
    (core : Core s.mem l d) (access : RecordAccess l code s) :
    NodesRecord.ARM64.Interface e := by
  refine ⟨(record_views s).headers v.valid core i j x,access.rights.grant g v,
    ?_⟩
  intro a hit owned
  exact private_text g v (visit_private g v owned) (.inl (access.text a hit))

theorem record_return (ret : NodesRecord.ARM64.Returned e t) : Returned s t := by
  obtain ⟨pc,sp,live,regs,x18,machine⟩ := ret.abi
  exact ⟨pc,sp,live,regs,PacketEncode.ARM64.platform_of_kept machine x18⟩

end Discv5.OnNodes.ARM64
