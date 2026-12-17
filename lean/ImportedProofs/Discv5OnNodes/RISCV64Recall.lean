import ImportedProofs.Discv5OnNodes.RISCV64Args

noncomputable section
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

theorem loadId_count (ret : Returned (load_beCall s base l.scratch.base) t) :
    t.regs.get? .x23 = s.regs.get? .x23 := by
  · have eq : t.regs.get? .x23 = (load_beCall s base l.scratch.base).regs.get? .x23 := ret.saved 8 (by decide)
    rw [eq]
    simp (disch := decide) only [load_beCall,called,advanceData,read_put_other]

theorem loadId_root (ret : Returned (load_beCall s base l.scratch.base) t) :
    t.regs.get? .x22 = s.regs.get? .x22 := by
  · have eq : t.regs.get? .x22 = (load_beCall s base l.scratch.base).regs.get? .x22 := ret.saved 7 (by decide)
    rw [eq]
    simp (disch := decide) only [load_beCall,called,advanceData,read_put_other]

theorem identify_count (ret : Returned (request_matchCall s base (identifier i) l.scratch.base) t) :
    t.regs.get? .x23 = s.regs.get? .x23 := by
  · have eq : t.regs.get? .x23 = (request_matchCall s base (identifier i) l.scratch.base).regs.get? .x23 := ret.saved 8 (by decide)
    rw [eq]
    simp (disch := decide) only [request_matchCall,called,advanceData,read_put_other]

theorem identify_root (ret : Returned (request_matchCall s base (identifier i) l.scratch.base) t) :
    t.regs.get? .x22 = s.regs.get? .x22 := by
  · have eq : t.regs.get? .x22 = (request_matchCall s base (identifier i) l.scratch.base).regs.get? .x22 := ret.saved 7 (by decide)
    rw [eq]
    simp (disch := decide) only [request_matchCall,called,advanceData,read_put_other]

theorem recordsField_count (ret : Returned (msg_field_2Call s base l.scratch.base) t) :
    t.regs.get? .x23 = s.regs.get? .x23 := by
  · have eq : t.regs.get? .x23 = (msg_field_2Call s base l.scratch.base).regs.get? .x23 := ret.saved 8 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_2Call,called,advanceData,read_put_other]

end Discv5.OnNodes.RISCV64
