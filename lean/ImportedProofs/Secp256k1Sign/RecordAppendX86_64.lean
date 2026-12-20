import ImportedProofs.Secp256k1Sign.RecordFinalX86_64
import ImportedProofs.Secp256k1Sign.RecordAppend

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

variable {state work base : Address} {l : LinkLayout} {x : Input}
    {kind : Envelope} {sig sig' : Bytes}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants continuation Observation)

variable {s t s' t' : Cpu} {events events' : List Observation} {g g' : Grants}

def bodyCall (l : LinkLayout) (base : Val) (kind : Envelope) (s : Cpu) :=
  enter kind.bodyEdge l base (execute bodyArgs s)

structure AppendRun (g : Grants) (l : LinkLayout) (base state work : Address) (kind : Envelope) (x : Input)
    (sig : Bytes) (s t : Cpu) (events : List Observation) : Prop where
  start : s.rip = base + bodyStart kind
  top : s.regs.rsp = work
  live : s.ms = none
  cursor : s.regs.rax = kind.cursor work (payload x).length
  size : s.regs.rbp = BitVec.ofNat 64 (payload x).length
  transfer : Transfer g (bodyCall l base kind s) t (payload x) events
  result : Assembled kind state work x sig (byteView s.mem) (byteView t.mem) t.regs.rax
  pc : t.rip = base + BitVec.ofNat 64 (site kind.bodyEdge + 5)
  stack : t.regs.rsp = work
  stateReg : t.regs.rbx = s.regs.rbx
  count : t.regs.rbp = s.regs.rbp
  recordBase : t.regs.r12 = s.regs.r12

theorem append_return (l : LinkLayout) (base : Val) (kind : Envelope) (s : Cpu) :
    continuation (bodyCall l base kind s) = base + BitVec.ofNat 64 (site kind.bodyEdge + 5) := by
  let u := execute bodyArgs s
  change (u.mem.writeSize .q (u.regs.rsp - 8#64) _).readSize .q (u.regs.rsp - 8#64) = _
  exact Crypto.X86_64.read64_write64 _ _ _

theorem append_run (space : Space state work) (pos : ToAppend kind work x sig (byteView s.mem))
    (pc : s.rip = base + bodyStart kind) (top : s.regs.rsp = work) (live : s.ms = none)
    (cursor : s.regs.rax = kind.cursor work (payload x).length)
    (len : s.regs.rbp = BitVec.ofNat 64 (payload x).length)
    (room : ReturnSpace state work s.regs.rsp)
    (loan : CopyLoan g (scratchInput work) (scratchOutput work) (bodyCall l base kind s)) :
    ∃ t events, AppendRun g l base state work kind x sig s t events := by
  have a := body_args s live
  let u := bodyCall l base kind s
  have same (p : Address) (away : ∀ j < 8, p ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      (byteView u.mem).cells p = (byteView s.mem).cells p := by
    change (byteView ((execute bodyArgs s).mem.writeSize .q
      ((execute bodyArgs s).regs.rsp - 8#64) _)).cells p = _
    rw [a.memory,a.stack]
    simp only [byteView,Arm64.Memory.ofFn,push_preserves away]
  have ready := pos.keep (t := byteView u.mem) (fun i hi => same _ (room.offWork i hi))
  have bound := pos.fits
  have count : u.regs.rdx.toNat = (payload x).length := by
    change (execute bodyArgs s).regs.rdx.toNat = _
    rw [a.size,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,events,done,written,next⟩ := loan.body space bound (a.source.trans top)
    (a.pointer.trans cursor) count pos.size ready.prior ready.front
  refine ⟨t,events,pc,top,live,cursor,len,done,written.assemble (fun i hi => same _ (room.offState i hi)) next,
    done.pc.trans (append_return _ _ _ _),?_,done.state.trans a.state,done.count.trans a.count,
    done.recordBase.trans a.recordBase⟩
  rw [done.stack]
  change (execute bodyArgs s).regs.rsp - 8#64 + 8#64 = _
  rw [a.stack,top,BitVec.sub_add_cancel]

theorem AppendRun.public (one : AppendRun g l base state work kind x sig s t events)
    (two : AppendRun g' l base state work kind x sig' s' t' events') : events = events' := by
  have a := body_args s one.live
  have b := body_args s' two.live
  apply one.transfer.public two.transfer
  refine ⟨rfl,?_,?_,?_,?_,(append_return _ _ _ _).trans (append_return _ _ _ _).symm⟩
  · exact (a.pointer.trans one.cursor).trans (b.pointer.trans two.cursor).symm
  · exact (a.source.trans one.top).trans (b.source.trans two.top).symm
  · exact (a.size.trans one.size).trans (b.size.trans two.size).symm
  · exact congrArg (fun r => r - 8#64) ((a.stack.trans one.top).trans (b.stack.trans two.top).symm)

end Discv5.RecordBuild.X86_64
