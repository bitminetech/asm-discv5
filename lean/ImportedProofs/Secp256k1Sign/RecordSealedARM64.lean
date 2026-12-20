import ImportedProofs.Secp256k1Sign.RecordAfterSignARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

def signatureCall (l : LinkLayout) (t : State) :=
  runDecoded (signatureArgs ++ [branch l .signature]) t

structure Sealed (l : LinkLayout) (base state work : Address) (x : Input)
    (sk : Vector UInt8 32) (m : Memory) (sig : ByteArray) (t u : State) (ys : List RLPBytes.ARM64.Access) : Prop where
  called : Seal state work x sig (signatureCall l t) u ys
  ok : signature x sk = .ok sig
  width : sig.size = 64
  fits : (payload x).length ≤ 233
  kept : StateKept m u.mem state
  pc : u.pc = base + bodyStart .record
  stack : u.sp = work
  stateReg : u.readReg64 .x19 = state
  count : u.readReg64 .x20 = BitVec.ofNat 64 (payload x).length

theorem ListRun.seal (h : ListRun l base state work .record x s t xs)
    (result : SignResult state work x sk m s.mem 0)
    (ptr : s.readReg64 .x19 = state) (len : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length)
    (loan : SignatureWindow state work (signatureCall l t)) :
    ∃ sig u ys, Sealed l base state work x sk m sig t u ys := by
  obtain ⟨sig,ok,width,raw⟩ := result.success rfl
  have pc : t.pc = base + 0xdc := by rw [h.pc,h.start,BitVec.add_assoc];rfl
  have ready := h.written.signature result.fits width raw
  have pos := signature_position pc l (sig := sig) (x := x)
    (by rw [h.stack];exact ready) (by rw [h.stack];exact h.next)
  rw [h.stack] at pos
  obtain ⟨u,ys,run⟩ := seal_run pos loan
  obtain ⟨_,back,_,mem,sp,st,count,_⟩ := signature_args l pc
  have same : StateKept t.mem (signatureCall l t).mem state := by
    rw [signatureCall,mem];intro _ _;rfl
  exact ⟨sig,u,ys,run,ok,width,result.fits,
    ((result.kept.trans h.written.kept).trans same).trans run.written.kept,
    run.done.restored.1.trans back,run.done.restored.2.1.trans (sp.trans h.stack),
    run.stateReg.trans (st.trans (h.stateReg.trans ptr)),run.count.trans (count.trans (h.count.trans len))⟩

theorem Sealed.assemble (a : Sealed l base state work x sk m sig t u ys)
    (room : Space state work) (loan : CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base .record u)) :
    ∃ v events, AppendRun l base state work .record x (unpack sig) u v events ∧
      Candidate m v.mem state work x sk sig ∧
      v.readReg64 .x0 = work + 1808 + BitVec.ofNat 64 (wire x sig).length ∧
      v.pc = base + 0xf4 ∧ v.sp = work ∧ v.readReg64 .x19 = state := by
  obtain ⟨v,events,ran⟩ := append_run room (a.called.written.record a.fits a.width)
    a.pc a.stack a.called.next a.count loan
  obtain ⟨candidate,next⟩ := ran.result.candidate room a.fits a.ok a.width a.kept
  exact ⟨v,events,ran,candidate,next,by rw [ran.pc,a.pc,BitVec.add_assoc];rfl,
    ran.stack,ran.stateReg.trans a.stateReg⟩

end Discv5.RecordBuild.ARM64
