import ImportedProofs.Discv5OnPong.RISCV64ChildStack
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

variable {u : Machine}
variable {c : RequestEnd.RISCV64.Driver p (childPC base .request_end) l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u}

theorem end_entry (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 86))
    (arg : EndArgs l j u)
    (h : Publication l i d (ramView p initial) (ramView p s)) (matchId : matched i = some j)
    (host : RequestEnd.RISCV64.PongHost c) :
    RequestEnd.RISCV64.Boundary c := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : ∀ a b, (RequestEnd.RISCV64.callerCode (childPC base .request_end)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have kept := host.image a ha
    have area := call.outer_inside o hb
    have z := o.linear.unique a b (o.envelope.held kept).1 (.inl (.inl (.inr area))) equal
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
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := by rw [RequestEnd.RISCV64.source,arg.second]; rfl
    ok := by rw [RequestEnd.RISCV64.statusArg,arg.third]; rfl
    peer := by rw [RequestEnd.RISCV64.source,arg.second]; rfl
    success := by rw [RequestEnd.RISCV64.statusArg,arg.third]; rfl
    before := (h.keep o.before.valid call.setup.same).next o.before o.retire matchId
    linear := o.linear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region }

theorem end_post {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 86))
    (h : Publication l i d (ramView p initial) (ramView p s))
    (env : RequestEnd.RISCV64.Boundary c)
    (run : RequestEnd.RISCV64.Execution c ys t) :
    Pinned p base l code initial (sitePC base 86) t ∧
    Closed l i d j (ramView p initial) (ramView p t) := by
  have checked := RISCV64.discv5_request_end.equal
  have result := (checked.reference
    p (childPC base .request_end) l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u c env ys t run).1
  have ret := checked.abi
    p (childPC base .request_end) l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u c env ys t run
  have save := (checked.concurrency
    p (childPC base .request_end) l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u c env ys t run).text
  exact ⟨call.resume ret save,⟨(ramView p u),h.keep o.before.valid call.setup.same,retired result⟩⟩

end Discv5.OnPong.RISCV64
