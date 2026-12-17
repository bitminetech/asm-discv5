import Equal.Discv5NodesRecordRISCV64
import ImportedProofs.Discv5OnNodes.Loans
import ImportedProofs.Discv5OnNodes.RISCV64Entry

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}



variable {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}

structure RecordAccess (l : Layout) (code : Address → Prop) (p : Placement) (base : Address) (s : Machine) : Prop where
  text : ∀ a, (NodesRecord.RISCV64.callerCode base).Contains a → code a
  rights : VisitRights l p.readable p.writable
  execute : ∀ a, (NodesRecord.RISCV64.callerCode base).Contains a → p.executable a
  normal : ∀ a, Private l a → p.ordinary (p.physical a) ∧
    (∃ byte, s.mem[(p.physical a).toNat]? = some byte)

theorem visit_interface (g : Bounds l code) (v : Space l d (reserve l code))
    (linear : RequestDispatch.RISCV64.Linear p l (reserve l code))
    (core : Core (ramView p s) l d) (access : RecordAccess l code p base s) :
    NodesRecord.RISCV64.Interface e := by
  refine ⟨(record_views p s).headers v.valid core i j x,access.rights.grant g v,
    fun a h => access.normal a (borrowed_private g v h),?_,?_⟩
  · intro a b own loan
    exact linear.unique a b ((visit_private g v own).area g v) ((borrowed_private g v loan).area g v)
  · intro a hit
    refine ⟨access.execute a hit,?_⟩
    intro b own same
    have codeAt : borrow l code a := .inl (access.text a hit)
    have place := visit_private g v own
    have eq := linear.unique a b (.inl (.inl (.inl codeAt))) (place.area g v) same
    exact private_text g v place (eq ▸ codeAt)

theorem record_return (ret : NodesRecord.RISCV64.Returned e t) : Returned s t := by
  obtain ⟨live,pc,sp,regs⟩ := ret.abi
  exact ⟨pc,sp,regs,Prod.ext (live.1.registers .x3 rfl) (live.1.registers .x4 rfl)⟩

end Discv5.OnNodes.RISCV64
