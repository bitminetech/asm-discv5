import ImportedProofs.Secp256k1Sign.RecordAfterSignX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

def signatureCall (l : LinkLayout) (base : Address) (t : Cpu) :=
  enter .signature l base (execute signatureArgs t)

structure Sealed (b : RLPBytes.X86_64.Authority) (l : LinkLayout) (base state work : Address) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (sig : ByteArray) (t u : Cpu) (ys : List RLPBytes.X86_64.Access) : Prop where
  called : Seal b state work x sig (signatureCall l base t) u ys
  ok : signature x sk = .ok sig
  width : sig.size = 64
  fits : (payload x).length ≤ 233
  kept : StateKept m (byteView u.mem) state
  pc : u.rip = base + bodyStart .record
  stack : u.regs.rsp = work
  stateReg : u.regs.rbx = state
  recordBase : u.regs.r12 = work + 1808
  count : u.regs.rbp = BitVec.ofNat 64 (payload x).length

theorem ListRun.seal (h : ListRun a l base state work .record x s t xs)
    (result : SignResult state work x sk m (byteView s.mem) 0)
    (ptr : s.regs.rbx = state) (len : s.regs.rbp = BitVec.ofNat 64 (payload x).length)
    (room : ReturnSpace state work t.regs.rsp)
    (loan : SignatureWindow b state work (signatureCall l base t)) :
    ∃ sig u ys, Sealed b l base state work x sk m sig t u ys := by
  obtain ⟨sig,ok,width,raw⟩ := result.success rfl
  have fit : (unpack sig).length = 64 := by simpa [unpack] using width
  have ready := h.written.signature result.fits width (raw.in_work 1712 rfl (by omega) h.prior)
  obtain ⟨pos,back,sp,st,count,record,same⟩ :=
    signature_position h.done.restored.2.2.1 l base (sig := sig) (state := state) (x := x)
      (by rw [h.stack];exact ready) (by rw [h.stack];exact h.next)
      (by rw [h.stack] at room ⊢;exact room)
  rw [h.stack] at pos sp
  obtain ⟨u,ys,run⟩ := seal_run pos loan
  refine ⟨sig,u,ys,run,ok,width,result.fits,
    (((result.kept.trans h.frame).trans h.written.kept).trans same).trans run.written.kept,
    run.done.restored.1.trans back,?_,run.stateReg.trans (st.trans (h.stateReg.trans ptr)),
    run.record.trans (record.trans (h.record rfl)),run.count.trans (count.trans (h.count.trans len))⟩
  rw [run.done.restored.2.1,sp,BitVec.sub_add_cancel]

theorem Sealed.assemble (h : Sealed b l base state work x sk m sig t u ys)
    (room : Space state work) (slot : ReturnSpace state work u.regs.rsp)
    (loan : CopyLoan g (scratchInput work) (scratchOutput work) (bodyCall l base .record u)) :
    ∃ v events, AppendRun g l base state work .record x (unpack sig) u v events ∧
      Candidate m (byteView v.mem) state work x sk sig ∧
      v.regs.rax = work + 1808 + BitVec.ofNat 64 (wire x sig).length ∧
      v.rip = base + 283 ∧ v.regs.rsp = work ∧ v.regs.rbx = state ∧ v.regs.r12 = work + 1808 := by
  obtain ⟨v,events,ran⟩ := append_run room (h.called.written.record h.fits h.width)
    h.pc h.stack h.called.done.restored.2.2.1 h.called.next h.count slot loan
  obtain ⟨candidate,next⟩ := ran.result.candidate room h.fits h.ok h.width h.kept
  exact ⟨v,events,ran,candidate,next,ran.pc,ran.stack,ran.stateReg.trans h.stateReg,
    ran.recordBase.trans h.recordBase⟩

end Discv5.RecordBuild.X86_64
