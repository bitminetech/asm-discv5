import ImportedProofs.Discv5RequestEnd.Loans
import ImportedProofs.Discv5RequestEnd.RISCV64Needle
noncomputable section

namespace Discv5.NodeFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

structure RequestEndHost (code : Address → Prop) (placement : Placement) (s : Machine) (base : Address) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 6832 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  platform : Boundary placement s base
  text : ∀ q, InputCode base q → code q
  outside : ¬ InputCode base (link s)
  resume : ∀ i < 4, code (link s + BitVec.ofNat 64 i)

end Discv5.NodeFind.RISCV64

namespace Discv5.CandidateFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.Reference.CandidateFind

structure RequestEndHost (code : Address → Prop) (placement : Placement) (s : Machine) (base : Address) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 10048 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  platform : Boundary placement s base
  text : ∀ q, InputCode base q → code q
  outside : ¬ InputCode base (link s)
  resume : ∀ i < 4, code (link s + BitVec.ofNat 64 i)

end Discv5.CandidateFind.RISCV64

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Machine} {dest stop : Address}

theorem Handoff.find_stack (call : Handoff p l code s u dest stop)
    (o : Start p base l i book d code initial) (hit : (NodeFind.RISCV64.stack u).Contains q) :
    LookupStart.Below l q := by
  obtain ⟨low,_,hi⟩ := call.bounds o
  change ((stackPointer u)-112#64).toNat ≤ q.toNat ∧ q.toNat < ((stackPointer u)-112#64).toNat + 112 at hit
  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (stackPointer u).toNat; omega),
    show (112#64).toNat = 112 by rfl] at hit
  unfold LookupStart.Below
  omega

theorem Handoff.search_stack (call : Handoff p l code s u dest stop)
    (o : Start p base l i book d code initial) (hit : (CandidateFind.RISCV64.stack u).Contains q) :
    LookupStart.Below l q :=
  call.find_stack o hit

end Discv5.RequestEnd.RISCV64
