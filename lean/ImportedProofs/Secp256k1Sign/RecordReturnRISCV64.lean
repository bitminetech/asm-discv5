import ImportedProofs.Secp256k1Sign.RecordListArgsRISCV64
import ImportedProofs.Secp256k1Sign.RecordUIntScheduleRISCV64
import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderRun

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects projectedCPU projected_reg
  PeerWrite applyHistory present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.StoreBE.RISCV64 (Placement)
open Discv5.Baseline (Region)

set_option maxRecDepth 38000
set_option maxHeartbeats 5000000

variable {s t : RegisterMachine} {init : CPU} {p : Placement} {base : Addr}
    {layout : TranslatedMemory} {m : Memory} {x : Input} {l : LinkLayout} {len : Addr}

theorem virtual_return {pc : Addr} (view : VirtualState layout s init)
    (ram : layout.Agrees t m) (slots : RLPBytes.RISCV64.Retains s t)
    (ip : t.regs.get? .PC = some pc) :
    VirtualState layout t (projectedCPU t m) ∧ (projectedCPU t m).pc = pc := by
  have regs := retained_gprs slots (present_of_view view.regs)
  have ret : (projectedCPU t m).pc = pc := by
    change (t.regs.get? .PC).getD 0 = _
    rw [ip];rfl
  refine ⟨⟨⟨by rw [ret,ip],?_⟩,ram⟩,ret⟩
  intro r
  rw [projected_reg]
  have has := regs r
  cases h : readGpr t r with
  | none => simp [h] at has
  | some v => rfl

section
open Discv5.RLPUInt.RISCV64 (Access Entry link pointer)
open Discv5.RLPUInt.RISCV64.Scheduled (Interleaved Authority)

theorem EncodedSequence.resume {events : List RLPUInt.RISCV64.Access}
    (done : EncodedSequence p l x s t events) (entry : Entry p s (sequenceBase l))
    (view : VirtualState layout s init) (ram : layout.Agrees t m)
    (auth : Authority layout p.ordinary p (sequenceBase l) s)
    (peers : List (Option (PeerWrite layout p.ordinary))) (ticks : peers.length = events.length) :
    let u := projectedCPU t m
    let out := applyHistory peers.reverse t
    Interleaved layout p.ordinary p (sequenceBase l) s peers events out ∧
    VirtualState layout t u ∧ u.pc = link s ∧ SystemRegistersAgree s t ∧ NativeEffects s t ∧
    RAMFrame p.ordinary s t ∧ u.reg 2 = init.reg 2 ∧ u.reg 9 = init.reg 9 ∧
    u.reg 18 = init.reg 18 ∧
    u.reg 10 = pointer s + BitVec.ofNat 64 (prefixBytes x 0).length := by
  obtain ⟨slots,path⟩ := sequence_schedule entry auth done.run peers ticks
  have kept := done.restored.2.2.2
  have sys : SystemRegistersAgree s t := by
    intro r outside
    apply kept.protectedRegisters
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  obtain ⟨mapped,ret⟩ := virtual_return view ram slots done.restored.1
  have safe := _root_.RISCV64.discv5_rlp_uint.equal.memorySafety p s (sequenceBase l) t events entry done.run
  refine ⟨path,mapped,ret,sys,⟨kept.effects,kept.tags,kept.choice,kept.counter⟩,safe.2.2,
    retained_reg view.regs ?_,retained_reg view.regs ?_,retained_reg view.regs ?_,?_⟩
  · exact congrArg (Option.map id) done.restored.2.1
  · exact congrArg (Option.map id) (kept.protectedRegisters .x9 rfl)
  · exact congrArg (Option.map id) (kept.protectedRegisters .x18 rfl)
  · rw [projected_reg,show readGpr t 10 = (t.regs.get? .x10).map id from rfl,done.cursor]
    rfl

end

section
open Discv5.RLPHeader.RISCV64 (Access Entry link pointer)
open Discv5.RLPHeader.RISCV64.Scheduled (Interleaved Authority)

theorem EncodedHeader.resume {events : List RLPHeader.RISCV64.Access}
    (done : EncodedHeader p base len s t events) (entry : Entry p s base)
    (view : VirtualState layout s init) (ram : layout.Agrees t m)
    (auth : Authority layout p.ordinary p base s)
    (peers : List (Option (PeerWrite layout p.ordinary))) (ticks : peers.length = events.length) :
    let u := projectedCPU t m
    let out := applyHistory peers.reverse t
    Interleaved layout p.ordinary p base s peers events out ∧
    VirtualState layout t u ∧ u.pc = link s ∧ SystemRegistersAgree s t ∧ NativeEffects s t ∧
    RAMFrame p.ordinary s t ∧ u.reg 2 = init.reg 2 ∧ u.reg 9 = init.reg 9 ∧
    u.reg 18 = init.reg 18 ∧
    u.reg 10 = pointer s + BitVec.ofNat 64 (RLPHeader.reference len 0xc0#64).length := by
  obtain ⟨last,complete,slots,_,schedule⟩ :=
    RLPHeader.RISCV64.Scheduled.execute entry auth
  obtain ⟨_,_,_,_,unique⟩ := _root_.RISCV64.discv5_rlp_header.equal.termination p s base entry
  have a := unique _ _ complete
  have b := unique _ _ done.run
  have same : last = t := a.1.trans b.1.symm
  have trace := a.2.trans b.2.symm
  subst last
  have path := (schedule peers (ticks.trans (congrArg List.length trace.symm))).path
  rw [trace] at path
  have kept := done.restored.2.2.2
  have sys : SystemRegistersAgree s t := by
    intro r outside
    apply kept.protectedRegisters
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  obtain ⟨mapped,ret⟩ := virtual_return view ram slots done.restored.1
  have safe := _root_.RISCV64.discv5_rlp_header.equal.memorySafety p s base t events entry done.run
  refine ⟨path,mapped,ret,sys,⟨kept.effects,kept.tags,kept.choice,kept.counter⟩,safe.2.2,
    retained_reg view.regs ?_,retained_reg view.regs ?_,retained_reg view.regs ?_,?_⟩
  · exact congrArg (Option.map id) done.restored.2.1
  · exact congrArg (Option.map id) (kept.protectedRegisters .x9 rfl)
  · exact congrArg (Option.map id) (kept.protectedRegisters .x18 rfl)
  · rw [projected_reg,show readGpr t 10 = (t.regs.get? .x10).map id from rfl,done.cursor]
    rfl

end

end Discv5.RecordBuild.RISCV64
