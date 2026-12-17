import ImportedProofs.Discv5OnPong.Loans
import ImportedProofs.Discv5OnNodes.ARM64Recover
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

structure AtChild (l : Layout) (u : State) : Prop where
  sp : u.sp = (top l)
  live : u.status = .Running

structure Handoff (l : Layout) (code : Address → Prop) (initial s u : State)
    (target back : Address) : Prop extends AtChild l u where
  pc : u.pc = target
  back : continuation u = back
  setup : Setup l code s.mem u.mem
  work : u.readReg64 (.gpr 28) = l.scratch.base
  fp : u.readReg64 (.gpr 29) = top l
  fixed : fixedRegs u = fixedRegs initial
  frame : Retained l code (pushed initial 6).mem u.mem

variable {u : State} {target back prev : Address}

theorem Handoff.resume (h : Handoff l code initial s u target back)
    (ret : Returned u t)
    (save : ∀ q, borrow l code q → t.mem.read8 q = u.mem.read8 q) :
Pinned l code initial back t := by
  exact ⟨ret.pc.trans h.back,ret.sp.trans h.sp,
    (ret.saved 28 (by decide) (by decide)).trans h.work,
    (ret.saved 29 (by decide) (by decide)).trans h.fp,ret.fixed.trans h.fixed,
    ret.running,fun q hit => (save q hit).trans (h.frame q hit)⟩

end Discv5.OnNodes.ARM64
