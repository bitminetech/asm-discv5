import Equal.Discv5NodesRecordX86_64
import ImportedProofs.Discv5OnNodes.Loans
import ImportedProofs.Discv5OnNodes.X86_64Entry

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}



variable {e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image}

structure RecordAccess (l : Layout) (code : Address → Prop) (s : Cpu) where
  text : ∀ a, (NodesRecord.X86_64.callerCode s).Contains a → code a
  grants : NodeAdd.X86_64.Grants
  rights : VisitRights l (fun a => grants.read a ∧ canonical a = true)
    (fun a => grants.write a ∧ canonical a = true)
  execute : NodeAdd.X86_64.Executable grants (NodesRecord.X86_64.callerCode s)

def visit_interface (g : Bounds l code) (v : Space l d (reserve l code))
    (core : Core (byteView s.mem) l d) (access : RecordAccess l code s) :
    NodesRecord.X86_64.Interface e := by
  refine ⟨(record_views s).headers v.valid core i j x,access.grants,access.rights.grant g v,
    access.execute,?_,fun _ h => return_free g v h⟩
  intro a hit owned
  exact private_text g v (visit_private g v owned) (.inl (access.text a hit))

theorem record_return (ret : NodesRecord.X86_64.Returned e t) : Returned s t := by
  obtain ⟨pc,sp,live,regs,fixed⟩ := ret.abi
  exact ⟨pc,sp,live,regs,fixed⟩

end Discv5.OnNodes.X86_64
