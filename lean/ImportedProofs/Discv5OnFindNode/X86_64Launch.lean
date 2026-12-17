import ImportedProofs.Discv5OnFindNode.X86_64Host
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open NodesPack (level outer InputAt)
open NodesSend (Request)

structure PackArgs (l : Layout) (d : SendMessage.Input) (r : Request) (flag : Word) (initial : Cpu) : Prop where
  work : initial.regs.rdi = l.scratch.base
  count : initial.regs.rsi = r.hi
  mode : initial.regs.rdx = flag
  total : initial.regs.rcx = r.total
  zero : r.start = 0
  data : InputAt l r d (byteView initial.mem)

variable {u : Cpu} {back flag : Address} {r : Request}
  {c : NodesPack.X86_64.Driver l (borrow l code) r d} {auth : MsgFinish.X86_64.Authority}

theorem launch_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .nodes_pack) back)
    (arg : PackArgs l d r flag u)
    (host : NodesPack.X86_64.FindHost code auth c u flag) :
    NodesPack.X86_64.Boundary auth c u flag := by
  have hi := o.envelope.top_nat
  have len : (outer l).bytes = 80 := by rw [outer,o.arch]
  rw [len] at hi
  have low : 72 ≤ u.regs.rsp.toNat := by
    rw [call.sp,BitVec.toNat_sub_of_le (by change 8 ≤ (top l).toNat; omega),
      show (8#64).toNat = 8 by rfl]
    omega
  have frame : (NodesPack.X86_64.stack u).base - 8#64 = level l := by
    change u.regs.rsp - 72#64 - 8#64 = _
    rw [call.sp,top,NodesPack.outer,Layout.linkBytes,o.arch]
    change (level l + 8#64 + 80#64) - 8#64 - 72#64 - 8#64 = _
    rw [BitVec.sub_sub _ 8#64 72#64,show 8#64 + 72#64 = 80#64 by rfl,BitVec.add_sub_cancel,BitVec.add_sub_cancel]
  have member (q : Address) (hit : (NodesPack.X86_64.stack u).Contains q) : (outer l).Contains q := by
    have eq : (NodesPack.X86_64.stack u).base = (outer l).base := by
      change u.regs.rsp - 72#64 = (outer l).base
      rw [call.sp,top,len,BitVec.sub_sub _ 8#64 72#64,
        show 8#64 + 72#64 = 80#64 by rfl,BitVec.add_sub_cancel]
    refine ⟨eq ▸ hit.1,?_⟩
    have upper := hit.2
    rw [eq] at upper
    rw [len]
    exact Nat.lt_of_lt_of_le upper (Nat.add_le_add_left (by decide : 72 ≤ 80) _)
  have apart : (NodesPack.X86_64.stack u).Disjoint (NodesPack.X86_64.callerCode u) := by
    intro q hit text
    exact o.envelope.child.outside q (.inl (host.image q text)) (member q hit)
  have ready : NodesPack.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  have origin : NodesPack.X86_64.Start l d r flag (borrow l code) u := {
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
    canonicalSite := host.canonicalSite
    direction := call.direction
    child := host.child
    back := host.back }
  exact ⟨⟨origin,host.inspect,host.mapping⟩,host.fetch,host.data⟩

end Discv5.OnFindNode.X86_64
