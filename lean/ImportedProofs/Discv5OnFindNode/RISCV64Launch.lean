import ImportedProofs.Discv5OnFindNode.RISCV64Host
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open NodesPack (level outer InputAt)
open NodesSend (Request)

structure PackArgs (l : Layout) (d : SendMessage.Input) (r : Request) (flag : Word) (p : Placement) (initial : Machine) : Prop where
  work : initial.regs.get? .x10 = some l.scratch.base
  count : initial.regs.get? .x11 = some r.hi
  mode : initial.regs.get? .x12 = some flag
  total : initial.regs.get? .x13 = some r.total
  zero : r.start = 0
  data : InputAt l r d (ramView p initial)

variable {u : Machine} {back flag : Address} {r : Request}
  {c : NodesPack.RISCV64.Driver p l (borrow l code) r d}

theorem launch_entry (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .nodes_pack) back)
    (arg : PackArgs l d r flag p u)
    (host : NodesPack.RISCV64.FindHost code (childPC base .nodes_pack) c u flag) :
    NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c u flag := by
  have hi := o.envelope.top_nat
  have len : (outer l).bytes = 112 := by rw [outer,o.arch]
  rw [len] at hi
  have loc : stackPointer u = top l := by rw [stackPointer,call.sp]; rfl
  have low : 112 ≤ (stackPointer u).toNat := by rw [loc]; omega
  have alignment : (stackPointer u).toNat % 16 = 0 := by
    rw [loc]
    exact o.envelope.aligned o.before.valid
  have frame : (stack u).base = level l := by
    change (stackPointer u) - 112#64 = _
    rw [loc,top,NodesPack.outer,Layout.linkBytes,o.arch]
    change (level l + 0#64 + 112#64) - 112#64 = _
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
  have reg : u.regs.get? .x2 = some (stackPointer u) := by rw [loc]; exact call.sp
  have apart : ∀ a b, (NodesPack.RISCV64.callerCode (childPC base .nodes_pack)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb same
    have text := host.image a ha
    have slot := member b hb
    have eq := o.unique a b (o.envelope.text text).1 (.inl (.inl (.inr slot))) same
    subst a
    exact o.envelope.child.outside _ (.inl text) slot
  have ready : NodesPack.RISCV64.SaveEntry p u (childPC base .nodes_pack) := {
    pc := call.pc
    stackReg := reg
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
  have origin : NodesPack.RISCV64.Start p (childPC base .nodes_pack) l d r flag (borrow l code) u := {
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
    image := fun q hit => .inl (host.image q hit)
    distinct := o.unique
    aligned := host.aligned
    region := host.region }
  exact ⟨⟨origin,host.guard,host.exit,host.inspect,host.mapping⟩,host.fetch,host.data⟩

end Discv5.OnFindNode.RISCV64
