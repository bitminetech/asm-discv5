import ImportedProofs.Discv5LookupAdvance.RISCV64Geometry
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

structure DistanceMapping (placement : Placement) (s : Machine) (base : Address) (code : Address → Prop) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (LookupDistances.RISCV64.callerCode base).Valid
  calleeValid : (LookupDistances.RISCV64.calleeCode base).Valid
  calleeBelow : 10416 ≤ base.toNat
  callerLoaded : LookupDistances.RISCV64.Loaded placement s base
  calleeLoaded : Discv5.LogDistance.RISCV64.LoadedImage (view placement s) (LookupDistances.RISCV64.target base)
  codeApart : (LookupDistances.RISCV64.calleeCode base).Disjoint (LookupDistances.RISCV64.callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ LookupDistances.RISCV64.InputCode base (link s)
  platform : LookupDistances.RISCV64.Boundary placement s base
  bodyText : ∀ q, (LookupDistances.RISCV64.callerCode base).Contains q → code q
  logText : ∀ q, (LookupDistances.RISCV64.calleeCode base).Contains q → code q
  backText : ∀ k < 4, code (link s+BitVec.ofNat 64 k)

end Discv5.LookupAdvance.RISCV64
