import ImportedProofs.Discv5Timers.RISCV64Mapping
import ImportedProofs.Discv5Timers.RISCV64PingCall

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

theorem ping_entry (j : Nat) (o : Start p base l i b allocated code initial)
    (call : Handoff p base l code initial s u (childPC base .request_start) (sitePC base (position (.allocation j))))
    (arg : PingArgs l j u)
    (hit : oldest i NodeFind.slotCount = some j)
    (data : Readable l code b i allocated (ramView p u) (.ping j))
    (host : RequestStart.RISCV64.LookupHost (c.ping j u)) :
    RequestStart.RISCV64.Boundary (c.ping j u) := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : ∀ a b, (RequestStart.RISCV64.callerCode (childPC base .request_start)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have kept := host.image a ha
    have area := call.outer_inside o hb
    have z := o.linear.unique a b (.inl (.inl (.inl kept))) (.inl (.inl (.inr area))) equal
    exact o.envelope.child.separate a kept (z.symm ▸ area)
  have ready : RequestStart.RISCV64.SaveEntry p u (childPC base .request_start) := {
    pc := call.pc
    stackReg := by rw [stackPointer,call.sp]; rfl
    stackLower := by omega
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
  have pre := (Ping.dispatch data hit).1
  exact {
    entry := ready
    arch := o.arch
    sp := call.ping_base o
    work := arg.first
    image := host.image
    peer := arg.second
    kind := arg.third
    count := arg.fourth
    dist := arg.fifth
    data := pre
    linear := o.ping_linear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region
    read := host.read }

end Discv5.Timers.RISCV64
