import ImportedProofs.Discv5RequestDispatch.RISCV64Known
import ImportedProofs.Discv5LookupAdvance.RISCV64Boot
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, loan l code q → n.read8 q = m.read8 q

structure Pinned  (p : Placement) (base : Address) (l : Layout) (i : Input) (code : Address → Prop) (initial : Machine) (next : Address) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some next
  sp : s.regs.get? .x2 = some (level l)
  work : s.regs.get? .x26 = some l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : Known s
  frame : Retained l code (ramView p (pushState p initial base 13)) (ramView p s)
  lookup : s.regs.get? .x9 = some (lookupArea l i.lookup).base

structure Indexed (p : Placement) (base : Address) (l : Layout) (i : Input) (code : Address → Prop) (initial : Machine) (next : Address) (s : Machine) : Prop extends
    Pinned p base l i code initial next s where
  tag : s.regs.get? .x22 = some (BitVec.ofNat 64 i.lookup.val)

structure Counting (p : Placement) (base : Address) (l : Layout) (i : Input) (code : Address → Prop) (initial : Machine) (pos total : Nat) (s : Machine) : Prop extends
    Indexed p base l i code initial (sitePC base 27) s where
  posReg : s.regs.get? .x19 = some (BitVec.ofNat 64 pos)
  totalReg : s.regs.get? .x18 = some (BitVec.ofNat 64 total)

structure Searching (p : Placement) (base : Address) (l : Layout) (i : Input) (code : Address → Prop) (initial : Machine) (pos : Nat) (pr : Progress) (next : Address) (s : Machine) : Prop extends
    Indexed p base l i code initial next s where
  posReg : s.regs.get? .x19 = some (BitVec.ofNat 64 pos)
  totalReg : s.regs.get? .x18 = some (BitVec.ofNat 64 pr.pending)
  heldReg : s.regs.get? .x21 = some (BitVec.ofNat 64 pr.held)

structure Focus (p : Placement) (base : Address) (l : Layout) (i : Input) (code : Address → Prop) (initial : Machine) (r : Fin 16) (pr : Progress) (next : Address) (s : Machine) : Prop extends
    Searching p base l i code initial r.val pr next s where
  atNode : s.regs.get? .x20 = some (candidateArea l i.lookup r).base

end Discv5.LookupAdvance.RISCV64
