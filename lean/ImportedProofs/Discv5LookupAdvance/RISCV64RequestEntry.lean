import ImportedProofs.Discv5LookupAdvance.RISCV64Host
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

variable {u : Machine} {io : SendMessage.Input} {args : RequestStart.Args}
variable {c : RequestStart.RISCV64.Driver p (childPC base .request_start) l io args (loan l code) u}

theorem request_entry (o : Start p base l i peers d code initial)
    (call : Handoff p l code s u (childPC base .request_start) (sitePC base 61))
    (arg : StartInput l i j cand u)
    (argsEq : args = parameters l i j cand)
    (ioEq : io = selectedInput l i peers (ramView p initial) d progress j)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers (ramView p initial) d code progress j.val (ramView p u))
    (host : RequestStart.RISCV64.LookupHost c) :
    RequestStart.RISCV64.Boundary c := by
  subst args io
  apply host.boundary
  obtain ⟨whereSP,low,alignment⟩ := call.bounds o
  have frame : (stack u).base = l.sp := by
    exact congrArg Region.base (call.distance_stack o)
  have member : ∀ q, (stack u).Contains q → (childFrame l).Contains q := by
    intro q hit
    change (LookupDistances.RISCV64.stack u).Contains q at hit
    rw [call.distance_stack o] at hit
    exact hit
  have reg : u.regs.get? .x2 = some (stackPointer u) := by rw [whereSP]; exact call.sp
  have apart : ∀ a b, (RequestStart.RISCV64.callerCode (childPC base .request_start)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have top := host.image a ha
    have temp := child_nested o.space (member b hb)
    have bytes : footprint l code b := temp.elim (fun v => .inr (.inl v))
      (fun v => .inr (.inr (.inl v)))
    have same := o.linear.unique a b (.inl top) bytes equal
    exact (loan_region o.space top).2 (same.symm ▸ temp)
  have ready : RequestStart.RISCV64.SaveEntry p u (childPC base .request_start) := {
    pc := call.pc
    stackReg := reg
    stackLower := low
    stackAligned := alignment
    saved := call.live
    callerValid := host.callerValid
    alignment := host.alignment
    outside := host.outside
    callerLoaded := host.callerLoaded
    profile := host.profile
    fetchRam := host.fetchRam
    stackWriteRam := host.stackWriteRam
    normal := host.normal
    contiguous := host.contiguous
    disjoint := apart }
  exact {
    entry := ready
    arch := o.arch
    sp := frame
    work := arg.first
    peer := arg.second
    kind := arg.third
    count := arg.fourth
    dist := arg.fifth
    image := host.image
    data := (data.select here).2
    linear := o.linear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region
    read := host.read }

end Discv5.LookupAdvance.RISCV64
