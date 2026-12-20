import ImportedProofs.Secp256k1Sign.RecordAppendRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address Region)
set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input} {kind : Envelope}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPHeader.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedCPU projected_reg
  NativeEffects applyHistory applyHistory_view PeerWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {s t s' t' : CPU} {m u m' u' : RegisterMachine} {layout : TranslatedMemory}
    {p : Placement} {xs ys : List RLPHeader.RISCV64.Access}
    {plan plan' : Nat → Option (PeerWrite layout p.ordinary)} {tick tick' : Nat}

theorem HeaderPosition.authority (pos : HeaderPosition kind work x m)
    (loan : HeaderWindow layout (storeLayout p) base state work m) (seen : ObservedWork layout work)
    (code : ∀ q, (textRegion base).Contains q → layout.observed q) :
    Scheduled.Authority layout p.ordinary (storeLayout p) base m := by
  have dst := (kind.region loan.toSpace pos.early).1
  refine ⟨fun _ h => h,?_,?_⟩
  · intro w j fit
    have bound : RLPHeader.Image.riscv64Bytes.length ≤ 68 := by decide +kernel
    rw [loan.mapping]
    exact w.apart _ (code _ (offset_in loan.extent (by omega)))
  · intro w q hit
    rw [pos.extent] at hit
    rw [loan.mapping]
    exact w.apart _ (seen _ (dst.contained _ hit))

def headPC (l : LinkLayout) (kind : Envelope) := linkedAddress l + relative l kind.edge

structure ListRun (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (state work : Address)
    (kind : Envelope) (x : Input) (s : CPU) (m : RegisterMachine) (plan : Nat → Option (PeerWrite layout p.ordinary))
    (tick : Nat) (u : RegisterMachine) (t : CPU) (trace : List RLPHeader.RISCV64.Access) : Prop where
  start : s.pc = linkedAddress l + BitVec.ofNat 64 (listStart kind)
  top : s.reg 2 + 112 = work
  startView : VirtualState layout m (listCall l kind s)
  pos : HeaderPosition kind work x m
  entry : Entry (storeLayout p) m (headPC l kind)
  done : EncodedHeader (storeLayout p) (headPC l kind) (BitVec.ofNat 64 (kind.amount (payload x).length)) m u trace
  sp : m.regs.get? .x2 = some (s.reg 2)
  back : link m = s.pc + listWidth kind
  written : Envelope.Written kind state work x s.mem t.mem
  path : Scheduled.Interleaved layout p.ordinary (storeLayout p) (headPC l kind) m (during (p := p) plan tick trace.length) trace
    (applyHistory (during (p := p) plan tick trace.length).reverse u)
  view : VirtualState layout (applyHistory (during (p := p) plan tick trace.length).reverse u) t
  effects : NativeEffects m (applyHistory (during (p := p) plan tick trace.length).reverse u)
  sys : SystemRegistersAgree m u
  frame : RAMFrame p.ordinary m u
  next : t.reg 10 = kind.dest work + BitVec.ofNat 64 (kind.bytes (payload x).length).length
  pc : t.pc = s.pc + listWidth kind
  stack : t.reg 2 = s.reg 2
  stateReg : t.reg 9 = s.reg 9
  count : t.reg 18 = s.reg 18

theorem list_run (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (listStart kind))
    (top : s.reg 2 + 112 = work) (early : (payload x).length ≤ 233)
    (len : s.reg 18 = BitVec.ofNat 64 (payload x).length)
    (prior : Buffer s.mem work (payload x)) (view : VirtualState layout m (listCall l kind s))
    (loan : HeaderWindow layout (storeLayout p) (headPC l kind) state work m) (seen : ObservedWork layout work)
    (code : ∀ q, (textRegion (headPC l kind)).Contains q → layout.observed q)
    (plan : Nat → Option (PeerWrite layout p.ordinary)) (tick : Nat) :
    ∃ u t trace, ListRun layout p l state work kind x s m plan tick u t trace := by
  have a := list_args l kind s
  have pos := a.position view early len
  rw [top] at pos
  have stack := view.regs.gprs 2
  have ra := view.regs.gprs 1
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id,id_eq,a.stack] at stack
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id,id_eq,a.link] at ra
  have back : link m = s.pc + listWidth kind := by rw [link,ra];rfl
  have ram := view.ram
  rw [a.memory] at ram
  obtain ⟨u,trace,done,memory,written,next⟩ := pos.run loan ram prior
  have entry := pos.entry loan
  obtain ⟨path,mapped,ip,sys,eff,frame,sp,st,count,cursor⟩ :=
    done.resume entry view memory (pos.authority loan seen code) _ (during_length (p := p) plan tick _)
  refine ⟨u,_,trace,pc,top,view,pos,entry,done,stack,back,written,path,applyHistory_view _ mapped,
    eff.trans ?_,sys,frame,?_,ip.trans back,sp.trans a.stack,st.trans a.state,count.trans a.count⟩
  · exact history_effects (p := p) _ u
  · rw [cursor,pos.dest];rfl

theorem ListRun.public (one : ListRun layout p l state work kind x s m plan tick u t xs)
    (two : ListRun layout p l state work kind x s' m' plan' tick' u' t' ys) : xs = ys := by
  apply header_trace one.entry two.entry _ one.done two.done
  refine ⟨one.pos.dest.trans two.pos.dest.symm,one.pos.size.trans two.pos.size.symm,
    one.pos.listTag.trans two.pos.listTag.symm,?_,?_⟩
  · rw [one.back,two.back,one.start,two.start]
  · have eq := one.top.trans two.top.symm
    rw [one.sp,two.sp];congr 1;bv_omega

end Discv5.RecordBuild.RISCV64
