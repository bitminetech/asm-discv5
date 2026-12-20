import ImportedProofs.Secp256k1Sign.RecordAfterSignRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

def signatureCall (l : LinkLayout) (t : CPU) :=
  entryState .signature l (linkedAddress l) (execute signatureArgs t)

def signaturePC (l : LinkLayout) := linkedAddress l + relative l .signature

private theorem enter_signature (l : LinkLayout) (t : CPU) :
    let z := entryState .signature l (linkedAddress l) t
    z.reg 1 = t.pc + 4 ∧ z.reg 2 = t.reg 2 ∧ z.reg 9 = t.reg 9 ∧
      z.reg 18 = t.reg 18 ∧ z.mem = t.mem := by
  simp (config := {decide := true}) [entryState,CPU.advance,CPU.put,CPU.reg]

structure Sealed (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (state work : Address)
    (x : Input) (sk : Vector UInt8 32) (m : Arm64.Memory) (sig : ByteArray) (t : CPU)
    (c : RegisterMachine) (env : Policy layout p) (now : Nat)
    (d : RegisterMachine) (u : CPU) (ys : List RLPBytes.RISCV64.Access) : Prop where
  called : Seal layout p (signaturePC l) state work x sig (signatureCall l t) c env now d u ys
  path : LogicalLocalPath l (linkedAddress l) t (slice l 63 2) (execute signatureArgs t)
  ok : signature x sk = .ok sig
  width : sig.size = 64
  fits : (payload x).length ≤ 233
  kept : StateKept m u.mem state
  pc : u.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart .record)
  stack : u.reg 2 + 112 = work
  stateReg : u.reg 9 = state
  count : u.reg 18 = BitVec.ofNat 64 (payload x).length

theorem ListRun.seal (h : ListRun layout p l state work .record x s a plan tick b t xs)
    (result : SignResult state work x sk m s.mem 0)
    (ptr : s.reg 9 = state) (len : s.reg 18 = BitVec.ofNat 64 (payload x).length)
    (code : CallerCode l t) (view : VirtualState layout c (signatureCall l t))
    (loan : ∀ sig, SignaturePosition work x sig c (signatureCall l t).mem →
      SignatureWindow layout p (signaturePC l) state work c)
    (seen : ∀ q, (textRegion (signaturePC l)).Contains q → layout.observed q)
    (env : Policy layout p) (now : Nat) :
    ∃ sig d u ys, Sealed layout p l state work x sk m sig t c env now d u ys := by
  obtain ⟨sig,ok,width,raw⟩ := result.success rfl
  have pc : t.pc = linkedAddress l + 0xc4 := by rw [h.pc,h.start,BitVec.add_assoc];rfl
  have ready := h.written.signature result.fits width raw
  have top : t.reg 2 + 112 = work := by rw [h.stack];exact h.top
  have pos := signature_position code pc (sig := sig) (x := x)
    (by rw [top];exact ready) (by rw [top];exact h.next) view
  rw [top] at pos
  obtain ⟨path,ip,mem,sp,st,count,_⟩ := signature_args code pc
  obtain ⟨ra,r2,r9,r18,ram⟩ := enter_signature l (execute signatureArgs t)
  have same : (signatureCall l t).mem = t.mem := ram.trans mem
  have entry : SignaturePosition work x sig c (signatureCall l t).mem := by rw [same];exact pos
  obtain ⟨d,u,ys,run⟩ := seal_run entry (loan sig entry) view seen env now
  have back := view.regs.gprs 1
  rw [show readGpr c 1 = (c.regs.get? .x1).map id from rfl,Option.map_id,id_eq,
    signatureCall,ra,ip,BitVec.add_assoc] at back
  refine ⟨sig,d,u,ys,run,path,ok,width,result.fits,?_,?_,?_,
    run.stateReg.trans (r9.trans (st.trans (h.stateReg.trans ptr))),
    run.count.trans (r18.trans (count.trans (h.count.trans len)))⟩
  · apply StateKept.trans _ run.written.kept
    rw [same];exact result.kept.trans h.written.kept
  · rw [run.pc,link,back];rfl
  · rw [run.stack,signatureCall,r2,sp];exact top

theorem Sealed.assemble (h : Sealed layout p l state work x sk m sig t c env now d u ys)
    (room : Space state work) (view : VirtualState layout n (bodyCall l .record u))
    (loan : CopyLoan layout p (bodyPC l .record) (scratchInput work) (scratchOutput work) n)
    (plan : Policy layout p) (tick : Nat) :
    ∃ f v events, AppendRun layout p l state work .record x (unpack sig) u n plan tick f v events ∧
      Candidate m v.mem state work x sk sig ∧
      v.reg 10 = work + 1808 + BitVec.ofNat 64 (wire x sig).length ∧
      v.pc = linkedAddress l + 0xd8 ∧ v.reg 2 + 112 = work ∧ v.reg 9 = state := by
  obtain ⟨f,v,events,ran⟩ := append_run room (h.called.written.record h.fits h.width)
    h.pc h.stack h.called.next h.count view loan plan tick
  obtain ⟨candidate,next⟩ := ran.result.candidate room h.fits h.ok h.width h.kept
  exact ⟨f,v,events,ran,candidate,next,by rw [ran.pc,h.pc,BitVec.add_assoc];rfl,
    by rw [ran.stack];exact h.stack,ran.stateReg.trans h.stateReg⟩

end Discv5.RecordBuild.RISCV64
