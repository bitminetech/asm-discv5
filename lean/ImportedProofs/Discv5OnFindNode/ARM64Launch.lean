import ImportedProofs.Discv5OnFindNode.ARM64Host
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open NodesPack (level outer InputAt)
open NodesSend (Request)

structure PackArgs (l : Layout) (d : SendMessage.Input) (r : Request) (flag : Word) (initial : State) : Prop where
  work : initial.readReg64 .x0 = l.scratch.base
  count : initial.readReg64 (.gpr 1) = r.hi
  mode : initial.readReg64 (.gpr 2) = flag
  total : initial.readReg64 (.gpr 3) = r.total
  zero : r.start = 0
  data : InputAt l r d initial.mem

variable {u : State} {back flag : Address} {r : Request}
  {c : NodesPack.ARM64.Driver l (borrow l code) r d}

theorem launch_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .nodes_pack) back)
    (arg : PackArgs l d r flag u)
    (host : NodesPack.ARM64.FindHost code c u flag) :
    NodesPack.ARM64.Boundary c u flag := by
  have hi := o.envelope.top_nat
  have len : (outer l).bytes = 96 := by rw [outer,o.arch]
  rw [len] at hi
  have low : 96 ≤ u.sp.toNat := by rw [call.sp]; omega
  have alignment : u.sp.toNat % 16 = 0 := by
    rw [call.sp]
    exact o.envelope.aligned o.before.valid
  have frame : (stack u).base = level l := by
    change u.sp - 96#64 = _
    rw [call.sp,top,NodesPack.outer,Layout.linkBytes,o.arch]
    change (level l + 0#64 + 96#64) - 96#64 = _
    rw [BitVec.add_sub_cancel,BitVec.add_zero]
  have member (q : Address) (hit : (stack u).Contains q) : (outer l).Contains q := by
    have eq : (stack u).base = (outer l).base := by
      rw [frame,outer,Layout.linkBytes,o.arch]
      exact (BitVec.add_zero _).symm
    refine ⟨eq ▸ hit.1,?_⟩
    have upper := hit.2
    rw [eq] at upper
    rw [len]
    exact upper
  have apart : (stack u).Disjoint (NodesPack.ARM64.callerCode u) := by
    intro q hit text
    exact o.envelope.child.outside q (.inl (host.image q text)) (member q hit)
  have ready : NodesPack.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := by omega
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
  have origin : NodesPack.ARM64.Start l d r flag (borrow l code) u := {
    space := o.envelope.child
    entry := ready
    arch := o.arch
    sp := frame
    work := arg.work
    count := arg.count
    mode := arg.mode
    total := arg.total
    zero := arg.zero
    data := arg.data
    image := fun q hit => .inl (host.image q hit) }
  exact ⟨⟨origin,host.guard,host.exit,host.inspect,host.mapping⟩,host.fetch,host.data⟩

end Discv5.OnFindNode.ARM64
