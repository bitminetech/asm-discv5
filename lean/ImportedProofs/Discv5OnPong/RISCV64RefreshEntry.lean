import ImportedProofs.Discv5OnPong.RISCV64EndEntry
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {u : Machine} {k : Nat} {seq : Word}
variable {c : RequestStart.RISCV64.Driver p (childPC base .request_start) (sendLayout l) (after i d) (ask l k) (borrow l code) u}

theorem refresh_entry (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_start) (sitePC base 99))
    (arg : RefreshArgs l k u)
    (h : Closed l i d j (ramView p initial) (ramView p s))
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (host : RequestStart.RISCV64.LookupHost c) :
    RequestStart.RISCV64.Boundary c := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : ∀ a b, (RequestStart.RISCV64.callerCode (childPC base .request_start)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have kept := host.image a ha
    have area := call.outer_inside o hb
    have z := o.linear.unique a b (o.envelope.held kept).1 (.inl (.inl (.inr area))) equal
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
  exact {
    entry := ready
    arch := o.arch
    sp := call.send_stack o
    work := arg.first
    image := host.image
    peer := arg.second
    kind := arg.third
    count := arg.fourth
    dist := arg.fifth
    data := (h.keep call.setup.same).start o.before o.dispatch ok update
    linear := o.sendLinear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region
    read := host.read }

theorem refresh_post {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_start) (sitePC base 99))
    (h : Closed l i d j (ramView p initial) (ramView p s))
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (env : RequestStart.RISCV64.Boundary c)
    (run : RequestStart.RISCV64.Execution c ys t) :
    Pinned p base l code initial (sitePC base 99) t ∧
    Result l i d code (ramView p initial) (ramView p t) := by
  have checked := (RISCV64.discv5_request_start.equal.reference
    p (childPC base .request_start) (sendLayout l) (after i d) (ask l k) (borrow l code) u c env ys t run).1
  have ret := checked.abi
  have saved : Returned u t := ⟨ret.pc,ret.sp,ret.saved,ret.fixed⟩
  exact ⟨call.resume saved (checked.text env.env.origin),
    refreshed o.before (h.keep call.setup.same) ok update checked.effect⟩

end Discv5.OnPong.RISCV64
