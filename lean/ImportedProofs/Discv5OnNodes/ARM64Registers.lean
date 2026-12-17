import ImportedProofs.Discv5OnNodes.ARM64Invariant
import ImportedProofs.Discv5NodesRecord.ARM64CommonRun

noncomputable section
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

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}


open Discv5.ENRDecode.ARM64.Architectural (registers clean)

private theorem extensional {a b : State} (fixed : fixedRegs a = fixedRegs b)
    (sp : a.sp = b.sp) (pc : a.pc = b.pc) (flags : a.pstate = b.pstate)
    (live : a.status = b.status)
    (gprs : ∀ r, a.readReg64 (.gpr r) = b.readReg64 (.gpr r)) :
    registers a = registers b := by
  have vec : a.vregs = b.vregs := congrArg Prod.fst fixed
  have fp : a.fpsr = b.fpsr := congrArg (fun t => t.2.1) fixed
  have tls : a.tpidrEl0 = b.tpidrEl0 := congrArg (fun t => t.2.2.1) fixed
  have g := funext gprs
  simp only [registers,clean,Crypto.ARM64.Imported.CPUProjection,
    Crypto.ARM64.Imported.CPUOverlay,State.setMem,sp,pc,flags,live,vec,fp,tls,g]

private theorem indices : ∀ r : BitVec 5,
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
    r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
    r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 := by
  decide +kernel

theorem visit_registers (a : Inv l i d code initial (.visit j x) s)
    (b : Inv l i d' code other (.visit j x) s')
    (fixed : fixedRegs initial = fixedRegs other) (pc : initial.pc = other.pc) :
    registers (nodes_recordCall initial.pc s) = registers (nodes_recordCall other.pc s') := by
  obtain ⟨h,_,row⟩ := a
  obtain ⟨h',_,row'⟩ := b
  have same := h.fixed.trans (fixed.trans h'.fixed.symm)
  have reserved : s.readReg64 (.gpr 18) = s'.readReg64 (.gpr 18) :=
    congrArg (fun t => t.2.2.2) same
  rw [pc]
  refine extensional same (h.sp.trans h'.sp.symm) rfl
    (row.flags.trans row'.flags.symm) (h.live.trans h'.live.symm) ?_
  intro r
  rcases indices r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.work.trans h'.work.symm
  · exact row.item.trans row'.item.symm
  · exact row.request.trans row'.request.symm
  · exact row.lookup.trans row'.lookup.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact reserved
  · exact row.request.trans row'.request.symm
  · exact row.index.trans row'.index.symm
  · exact row.limit.trans row'.limit.symm
  · exact row.origin.trans row'.origin.symm
  · exact row.lookup.trans row'.lookup.symm
  · exact row.item.trans row'.item.symm
  · exact row.count.trans row'.count.symm
  · rfl
  · rfl
  · exact h.work.trans h'.work.symm
  · exact h.fp.trans h'.fp.symm
  · rfl
  · rfl

end Discv5.OnNodes.ARM64
