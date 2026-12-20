import ImportedProofs.Secp256k1Sign.RecordFinalRISCV64
import ImportedProofs.Secp256k1Sign.RecordAppend

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

variable {state work base : Address} {l : LinkLayout} {x : Input}
    {kind : Envelope} {sig sig' : Bytes}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement link pointer sourcePointer count output)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState applyHistory projectedCPU projected_reg NativeEffects)

variable {s t s' t' : CPU} {events events' : List Copy.RISCV64.Access} {p : Placement}
    {m u m' u' : RegisterMachine} {layout : TranslatedMemory}
    {plan plan' : Policy layout p} {tick tick' : Nat}

def bodyPC (l : LinkLayout) (kind : Envelope) := linkedAddress l + relative l kind.bodyEdge

structure AppendRun (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (kind : Envelope) (x : Input) (sig : Bytes) (s : CPU)
    (m : RegisterMachine) (plan : Policy layout p) (tick : Nat)
    (u : RegisterMachine) (t : CPU) (events : List Copy.RISCV64.Access) : Prop where
  start : s.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart kind)
  top : s.reg 2 + 112 = work
  startView : VirtualState layout m (bodyCall l kind s)
  source : sourcePointer m = work
  cursor : pointer m = kind.cursor work (payload x).length
  size : (output m).size = (payload x).length
  sp : m.regs.get? .x2 = some (s.reg 2)
  back : link m = s.pc + 8
  transfer : Transfer layout p (bodyPC l kind) m u (bodyCall l kind s).mem (payload x) events plan tick
  result : Assembled kind state work x sig s.mem t.mem (t.reg 10)
  memory : t.mem = s.mem.writeBytes (kind.cursor work (payload x).length) (payload x)
  view : VirtualState layout (applyHistory (during plan tick events.length).reverse u) t
  effects : NativeEffects m (applyHistory (during plan tick events.length).reverse u)
  sys : SystemRegistersAgree m u
  pc : t.pc = s.pc + 8
  stack : t.reg 2 = s.reg 2
  stateReg : t.reg 9 = s.reg 9
  count : t.reg 18 = s.reg 18

theorem append_run (space : Space state work) (pos : ToAppend kind work x sig s.mem)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart kind)) (top : s.reg 2 + 112 = work)
    (cursor : s.reg 10 = kind.cursor work (payload x).length)
    (len : s.reg 18 = BitVec.ofNat 64 (payload x).length)
    (view : VirtualState layout m (bodyCall l kind s))
    (loan : CopyLoan layout p (bodyPC l kind) (scratchInput work) (scratchOutput work) m)
    (plan : Policy layout p) (tick : Nat) :
    ∃ u t events, AppendRun layout p l state work kind x sig s m plan tick u t events := by
  have a := body_args l kind s
  have ready : ToAppend kind work x sig (bodyCall l kind s).mem := by rw [a.memory];exact pos
  have bound := pos.fits
  have ten := view.regs.gprs 10
  have eleven := view.regs.gprs 11
  have twelve := view.regs.gprs 12
  have stack := view.regs.gprs 2
  have ra := view.regs.gprs 1
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id,id_eq,a.pointer,cursor] at ten
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq,a.source,top] at eleven
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq,a.size,len] at twelve
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id,id_eq,a.stack] at stack
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id,id_eq,a.link] at ra
  have src : sourcePointer m = work := by rw [sourcePointer,eleven];rfl
  have dst : pointer m = kind.cursor work (payload x).length := by rw [pointer,ten];rfl
  have back : link m = s.pc + 8 := by rw [link,ra];rfl
  have size : (output m).size = (payload x).length := by
    simp only [output,count,twelve,Option.getD_some,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (payload x).length < 2^64)]
  obtain ⟨u,events,mem,done,ram,written,next⟩ := loan.body view.ram plan tick space bound
    src dst size pos.size ready.prior ready.front
  obtain ⟨mapped,eff,sys,ip,sp,st,n,_⟩ := done.resume view ram
  refine ⟨u,projectedCPU u mem,events,pc,top,view,src,dst,size,stack,back,done,?_,?_,mapped,eff,sys,
    ip.trans back,sp.trans a.stack,st.trans a.state,n.trans a.count⟩
  swap
  · change mem = _
    rw [written.effect,a.memory]
  apply written.assemble
  · rw [a.memory];intro _ _;rfl
  · rw [projected_reg,show readGpr u 10 = (u.regs.get? .x10).map id from rfl,next];rfl

theorem AppendRun.public (one : AppendRun layout p l state work kind x sig s m plan tick u t events)
    (two : AppendRun layout p l state work kind x sig' s' m' plan' tick' u' t' events') : events = events' := by
  apply one.transfer.public two.transfer
  refine ⟨one.cursor.trans two.cursor.symm,one.source.trans two.source.symm,
    one.size.trans two.size.symm,?_,?_⟩
  · have eq := one.top.trans two.top.symm
    rw [one.sp,two.sp];congr 1;bv_omega
  · rw [one.back,two.back,one.start,two.start]

end Discv5.RecordBuild.RISCV64
