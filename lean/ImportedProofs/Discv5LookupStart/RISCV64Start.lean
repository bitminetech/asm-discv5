import ImportedProofs.Discv5LookupStart.Space
import ImportedProofs.Discv5LookupStart.RISCV64Insert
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

def source (initial : Machine) : Address := (initial.regs.get? .x11).getD 0

def first (p : Placement) (base : Address) (initial : Machine) (l : Layout) :=
  setupCall (pushState p initial base 13) base l.scratch.base (source initial)

def startTrace (base : Address) (initial : Machine) (l : Layout) :=
  ((observed initial base (siteAt 0) :: spillTrace initial base 13) ++ setupEvents base) ++ tableTrace base l.scratch.base

structure Start (p : Placement) (base : Address) (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) : Prop where
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = top l
  work : initial.regs.get? .x10 = some l.scratch.base
  peer : initial.regs.get? .x11 = some (source initial)
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  input : Source l (source initial) code
  before : Before l i book d code (source initial) (ramView p initial)
  cap : d.capacity = i.capacity
  used : d.used = i.used
  linear : Linear p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  read : WordRead p (put (first p base initial l) .nextPC (fallPC base 16)) (l.scratch.base+8#64)

namespace Start
variable (o : Start p base l i book d code initial)
include o

theorem parent : own l = ⟨(stack initial).base,112⟩ := by
  unfold own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.linear.unique q b area (.inl (.inl (.inr loc))) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem initial_path :
    BodyReplay base (link initial) initial
      ((observed initial base (siteAt 0) :: spillTrace initial base 13) ++ setupEvents base) (first p base initial l) := by
  have pc := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  exact (setup o.entry).1.append (setup_call o.region pc arg
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.peer)).1

end Start
end Discv5.LookupStart.RISCV64
