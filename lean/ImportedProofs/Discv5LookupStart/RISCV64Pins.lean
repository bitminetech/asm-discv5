import ImportedProofs.Discv5LookupStart.RISCV64Boot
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

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned  (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (next : Address) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some next
  sp : s.regs.get? .x2 = some (top l)
  work : s.regs.get? .x26 = some l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : Known s
  frame : Retained l code (ramView p (pushState p initial base 13)) (ramView p s)
  target : s.regs.get? .x9 = some (source initial)

def pointer (l : Layout) (n : Nat) : Address := l.state + BitVec.ofNat 64 (238000+1848*n)

structure Search (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (n : Nat) (next : Address) (s : Machine) : Prop extends
    Pinned p base l code initial next s where
  loc : s.regs.get? .x18 = some (pointer l n)
  count : s.regs.get? .x19 = some (BitVec.ofNat 64 (4-n))

structure Selected (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (k : Fin 4) (next : Address) (s : Machine) : Prop extends
    Pinned p base l code initial next s where
  loc : s.regs.get? .x18 = some (lookupArea l k).base

structure Scan (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (k : Fin 4) (n : Nat) (next : Address) (s : Machine) : Prop extends
    Selected p base l code initial k next s where
  node : s.regs.get? .x20 = some (memberArea l n).base
  count : s.regs.get? .x21 = some (BitVec.ofNat 64 (442-n))

end Discv5.LookupStart.RISCV64
