import ImportedProofs.Discv5Timers.RISCV64Mapping
import ImportedProofs.Discv5Timers.RISCV64RetireHost
import ImportedProofs.Discv5Timers.RISCV64RetireCall

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open Discv5.Bucket.RISCV64 (stackPointer)

theorem retire_entry (r : Fin 32) (o : Start p base l i b allocated code initial)
    (call : Handoff p base l code initial s u (childPC base .request_end) (sitePC base (position (.nextRequest r.val))))
    (arg : RetireArgs l i r u)
    (due : (i.request r.val).expired i.now)
    (data : Readable l code b i allocated (ramView p u) (.retire r.val))
    (host : RequestEnd.RISCV64.TimerHost (c.retire r u)) :
    RequestEnd.RISCV64.Boundary (c.retire r u) := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : ∀ a b, (RequestEnd.RISCV64.callerCode (childPC base .request_end)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have kept := host.image a ha
    have area := call.outer_inside o hb
    have z := o.linear.unique a b (.inl (.inl (.inl kept))) (.inl (.inl (.inr area))) equal
    exact o.envelope.child.separate a kept (z.symm ▸ area)
  have ready : RequestEnd.RISCV64.SaveEntry p u (childPC base .request_end) := {
    pc := call.pc
    stackReg := by rw [stackPointer,call.sp]; rfl
    stackLower := by omega
    stackAligned := alignment
    saved := call.live
    callerValid := host.callerValid
    alignment := host.alignment
    outside := host.outside
    callerLoaded := host.callerLoaded
    integerM := host.integerM
    optionalM := host.optionalM
    profile := host.profile
    fetchRam := host.fetchRam
    stackWriteRam := host.stackWriteRam
    normal := host.normal
    contiguous := host.contiguous
    disjoint := apart }
  obtain ⟨req,ok,_,pre⟩ := (data r rfl).dispatch due
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := by rw [RequestEnd.RISCV64.source,arg.second]; exact req.symm
    ok := by rw [RequestEnd.RISCV64.statusArg,arg.third]; exact ok.symm
    peer := by rw [RequestEnd.RISCV64.source,arg.second]; rfl
    success := by rw [RequestEnd.RISCV64.statusArg,arg.third]; rfl
    before := ⟨r,pre⟩
    linear := o.linear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region }

end Discv5.Timers.RISCV64
