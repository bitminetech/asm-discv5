import ImportedProofs.Discv5LookupAdvance.X86_64Host
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Cpu} {io : SendMessage.Input} {args : RequestStart.Args} {auth : MsgFinish.X86_64.Authority}
variable {c : RequestStart.X86_64.Driver l io args (loan l code) u}

theorem request_entry (o : Start l i peers d code initial)
    (parent : Focus l i code initial j progress (sitePC initial.rip 48) s)
    (call : Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51))
    (arg : StartInput l i j cand u)
    (argsEq : args = parameters l i j cand)
    (ioEq : io = selectedInput l i peers (byteView initial.mem) d progress j)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers (byteView initial.mem) d code progress j.val (byteView u.mem))
    (host : RequestStart.X86_64.LookupHost auth c) :
    RequestStart.X86_64.Boundary auth c := by
  subst args io
  apply host.boundary
  obtain ⟨whereSP,low,alignment⟩ := call.bounds o
  have frame : (RequestStart.X86_64.stack u).base - 8#64 = l.sp := by
    change u.regs.rsp - 56#64 - 8#64 = _
    rw [whereSP,BitVec.sub_sub]
    have high : (upper l).bytes = 64 := by unfold upper; rw [o.arch]
    have eq := child_top l
    rw [high] at eq
    exact eq
  have dir : u.flags.df = false := by
    have eq := call.fixed.trans parent.fixed
    simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at eq
    exact eq.2.2.2.2.2.trans o.direction
  have member : ∀ q, (RequestStart.X86_64.stack u).Contains q → (childFrame l).Contains q := by
    intro q hit
    change (u.regs.rsp-56#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-56#64).toNat + 56 at hit
    rw [BitVec.toNat_sub_of_le (by change 56 ≤ u.regs.rsp.toNat; omega),show (56#64).toNat = 56 by rfl,
      whereSP,o.envelope.level_nat] at hit
    have size : (upper l).bytes = 64 := by unfold upper; rw [o.arch]
    change l.sp.toNat ≤ q.toNat ∧ q.toNat < l.sp.toNat + (upper l).bytes
    omega
  have apart : (RequestStart.X86_64.stack u).Disjoint (RequestStart.X86_64.callerCode u) := by
    intro q memberQ hit
    exact (loan_region o.space (host.image q hit)).2 (child_nested o.space (member q memberQ))
  have ready : RequestStart.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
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
    direction := dir
    child := host.child
    valid := host.valid
    back := host.back }

end Discv5.LookupAdvance.X86_64
