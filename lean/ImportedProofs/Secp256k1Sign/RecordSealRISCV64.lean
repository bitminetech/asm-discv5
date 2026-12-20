import ImportedProofs.Secp256k1Sign.RecordSeal
import ImportedProofs.Secp256k1Sign.RecordSignatureRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address Region)
set_option maxHeartbeats 2500000
set_option maxRecDepth 36000

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedCPU projected_reg
  NativeEffects applyHistory applyHistory_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {state work base : Address} {s u t v : RegisterMachine} {x : Input} {sig sig' : ByteArray}
  {l : LinkLayout} {events events' : List RLPBytes.RISCV64.Access} {p : Placement}
  {layout : TranslatedMemory} {plan plan' : Policy layout p} {tick tick' : Nat}
  {init init' cpu cpu' : CPU}

theorem signature_position (code : CallerCode l init) (pc : init.pc = linkedAddress l + 0xc4)
    (ready : SigInput (init.reg 2 + 112) x sig init.mem)
    (cursor : init.reg 10 = sigStart (init.reg 2 + 112) x)
    (view : VirtualState layout s (entryState .signature l (linkedAddress l) (execute signatureArgs init))) :
    SignaturePosition (init.reg 2 + 112) x sig s init.mem := by
  obtain ⟨_,_,_,_,_,_,dst,src,size⟩ := signature_args code pc
  have a := view.regs.gprs 10
  have b := view.regs.gprs 11
  have c := view.regs.gprs 12
  rw [show readGpr s 10 = (s.regs.get? .x10).map id from rfl,Option.map_id,id_eq] at a
  rw [show readGpr s 11 = (s.regs.get? .x11).map id from rfl,Option.map_id,id_eq] at b
  rw [show readGpr s 12 = (s.regs.get? .x12).map id from rfl,Option.map_id,id_eq] at c
  generalize eq : execute signatureArgs init = out at a b c dst src size
  have q10 : (entryState .signature l (linkedAddress l) out).reg 10 = out.reg 10 := by
    simp [entryState,CPU.put,CPU.reg]
  have q11 : (entryState .signature l (linkedAddress l) out).reg 11 = out.reg 11 := by
    simp [entryState,CPU.put,CPU.reg]
  have q12 : (entryState .signature l (linkedAddress l) out).reg 12 = out.reg 12 := by
    simp [entryState,CPU.put,CPU.reg]
  rw [q10] at a
  rw [q11] at b
  rw [q12] at c
  refine ⟨ready,?_,?_,?_⟩
  · rw [source,b,Option.getD_some]
    rw [src,BitVec.add_assoc];rfl
  · rw [inputValue,c,Option.getD_some];exact size
  · rw [pointer,a,Option.getD_some];exact dst.trans cursor

theorem SignaturePosition.authority (pos : SignaturePosition work x sig s init.mem)
    (loan : SignatureWindow layout p base state work s) (view : VirtualState layout s init)
    (code : ∀ q, (textRegion base).Contains q → layout.observed q) :
    Scheduled.Authority layout p.ordinary p base s := by
  obtain ⟨src,dst,_,_⟩ := sig_geometry loan.toSpace pos.ready.fits
  refine ⟨fun _ h => h,?_,?_,?_⟩
  · intro w j fit
    have len : RLPBytes.Image.riscv64Bytes.length ≤ 112 := by decide +kernel
    rw [loan.mapping]
    exact w.apart _ (code _ (offset_in loan.extent (by omega)))
  · intro w q hit
    rw [input,pos.ptr,pos.size] at hit
    rw [loan.mapping]
    exact w.apart _ (loan.observed _ (src.contained _ hit))
  · intro w q hit
    rw [output,result,pos.cursor,pos.bytes loan view.ram] at hit
    change (⟨sigStart work x,(field sig.data.toList).length⟩ : Region).Contains q at hit
    rw [pos.ready.size] at hit
    rw [loan.mapping]
    exact w.apart _ (loan.observed _ (dst.contained _ hit))

structure Seal (layout : TranslatedMemory) (p : Placement) (base state work : Address)
    (x : Input) (sig : ByteArray) (init : CPU) (s : RegisterMachine) (plan : Policy layout p) (tick : Nat)
    (t : RegisterMachine) (cpu : CPU) (events : List RLPBytes.RISCV64.Access) : Prop where
  startView : VirtualState layout s init
  pos : SignaturePosition work x sig s init.mem
  entry : Entry p s base
  done : EncodedField p base sig.data.toList s t events
  memory : cpu.mem = init.mem.writeBytes (sigStart work x) (field sig.data.toList)
  written : SigWritten state work x sig init.mem cpu.mem
  path : Scheduled.Interleaved layout p.ordinary p base s (during plan tick events.length) events
    (applyHistory (during plan tick events.length).reverse t)
  view : VirtualState layout (applyHistory (during plan tick events.length).reverse t) cpu
  effects : NativeEffects s (applyHistory (during plan tick events.length).reverse t)
  sys : SystemRegistersAgree s t
  frame : RAMFrame p.ordinary s t
  pc : cpu.pc = link s
  stack : cpu.reg 2 = init.reg 2
  stateReg : cpu.reg 9 = init.reg 9
  count : cpu.reg 18 = init.reg 18
  next : cpu.reg 10 = Envelope.record.cursor work (payload x).length

theorem seal_run (pos : SignaturePosition work x sig s init.mem) (loan : SignatureWindow layout p base state work s)
    (view : VirtualState layout s init) (code : ∀ q, (textRegion base).Contains q → layout.observed q)
    (plan : Policy layout p) (tick : Nat) :
    ∃ t cpu events, Seal layout p base state work x sig init s plan tick t cpu events := by
  obtain ⟨t,trace,m,done,ram,mem,written,next⟩ := pos.run loan view.ram
  have entry := pos.entry loan view.ram
  obtain ⟨mapped,pc,sys,effects,frame⟩ := done.returns entry view ram
  obtain ⟨stack,stateReg,_⟩ := done.registers view.regs m
  obtain ⟨_,actual⟩ := byte_schedule entry (pos.authority loan view code) done.run _ (during_length plan tick _)
  refine ⟨t,projectedCPU t m,trace,view,pos,entry,done,mem,written,actual,applyHistory_view _ mapped,
    effects.trans (history_effects (p := p) _ t),sys,frame,pc,stack,stateReg,retained_reg view.regs ?_,?_⟩
  · exact congrArg (Option.map id) (done.restored.2.2.2.protectedRegisters .x18 rfl)
  rw [projected_reg,show readGpr t 10 = (t.regs.get? .x10).map id from rfl,next]
  rfl

theorem Seal.public (one : Seal layout p base state work x sig init s plan tick t cpu events)
    (two : Seal layout p base state work x sig' init' u plan' tick' v cpu' events') :
    events.map byteAccess = events'.map byteAccess :=
  signature_access one.entry two.entry one.done.run two.done.run
    (one.pos.cursor.trans two.pos.cursor.symm) (one.pos.ptr.trans two.pos.ptr.symm) one.pos.size two.pos.size

end Discv5.RecordBuild.RISCV64
