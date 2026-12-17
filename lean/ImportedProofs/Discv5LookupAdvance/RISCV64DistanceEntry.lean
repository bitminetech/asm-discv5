import ImportedProofs.Discv5LookupAdvance.RISCV64Mapping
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

theorem distance_entry {u : Machine} (o : Start p base l i peers d code initial)
    (call : Handoff p l code s u (childPC base .lookup_distances) (sitePC base 54))
    (arg : DistanceInput l i j u) (map : DistanceMapping p u (childPC base .lookup_distances) code) :
    LookupDistances.RISCV64.Entry p u (childPC base .lookup_distances) := by
  obtain ⟨whereSP,low,alignment⟩ := call.bounds o
  obtain ⟨left,right,addresses⟩ := arg.areas o.space.valid
  have stackEq := call.distance_stack o
  have noText : ∀ q, code q → ¬ (LookupDistances.RISCV64.stack u).Contains q := by
    rw [stackEq]
    exact fun q inCode hit => (loan_region o.space (.inl inCode)).2 (child_nested o.space hit)
  have noData : ∀ q, (LookupDistances.RISCV64.stack u).Contains q →
      ¬ ((LookupDistances.RISCV64.targetId u).Contains q ∨ (LookupDistances.RISCV64.remoteId u).Contains q) := by
    rw [stackEq]
    exact fun q hit data => child_apart o.space hit (addresses q data)
  have stackReg : u.regs.get? .x2 = some (stackPointer u) := by rw [whereSP]; exact call.sp
  have leftReg : u.regs.get? .x10 = some (LogDistance.RISCV64.pointer u) := by
    rw [LogDistance.RISCV64.pointer,arg.first]
    rfl
  have rightReg : u.regs.get? .x11 = some (LogDistance.RISCV64.rightPointer u) := by
    rw [LogDistance.RISCV64.rightPointer,arg.second]
    rfl
  have linkReg : u.regs.get? .x1 = some (link u) := by
    obtain ⟨v,hv⟩ := call.live 0 (by decide)
    change u.regs.get? .x1 = some v at hv
    rw [link,hv]
    rfl
  have apart : ∀ q, (LookupDistances.RISCV64.stack u).Contains q →
      ¬ LookupDistances.RISCV64.InputCode (childPC base .lookup_distances) q ∧ ¬ LookupDistances.RISCV64.InputData u q := by
    intro q hit
    exact ⟨fun bad => noText q (bad.elim (map.bodyText q) (map.logText q)) hit,noData q hit⟩
  exact {
    pc := call.pc
    alignment := map.alignment
    callerValid := map.callerValid
    calleeValid := map.calleeValid
    calleeBelow := map.calleeBelow
    callerLoaded := map.callerLoaded
    calleeLoaded := map.calleeLoaded
    codeApart := map.codeApart
    stackReg := stackReg
    stackAligned := alignment
    stackLower := low
    stackApart := apart
    leftReg := leftReg
    rightReg := rightReg
    leftValid := left
    rightValid := right
    linkReg := linkReg
    linkAligned := map.linkAligned
    linkExecutable := map.linkExecutable
    linkApart := ⟨map.linkApart,fun k hk => noText _ (map.backText k hk)⟩
    saved := call.live
    platform := map.platform }

end Discv5.LookupAdvance.RISCV64
