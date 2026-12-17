import ImportedProofs.Discv5LookupStart.RISCV64Loans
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

structure InsertMapping (p : Placement) (s : Machine) (base : Address) (program : Address → Prop) : Prop where
  textValid : ∀ r ∈ CandidateInsert.RISCV64.text base, r.Valid
  textDisjoint : (CandidateInsert.RISCV64.text base).Pairwise Region.Disjoint
  alignment : base.toNat % 4 = 0
  calleeBelow : 10272 ≤ base.toNat
  loaded : CandidateInsert.RISCV64.ImageLoaded p s base CandidateInsert.RISCV64.image
  calleeLoaded : ∀ callee, CandidateInsert.RISCV64.ImageLoaded p s (CandidateInsert.RISCV64.childPC base callee) (CandidateInsert.RISCV64.childImage callee)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkOutside : ¬CandidateInsert.RISCV64.InputCode base (link s)
  platform : CandidateInsert.RISCV64.Boundary p s base
  bodyText : ∀ q, CandidateInsert.RISCV64.InputCode base q → program q
  backText : program (link s)

end Discv5.LookupStart.RISCV64
