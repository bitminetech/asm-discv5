import ImportedProofs.Discv5OnHandshake.RISCV64RecordWitness
import ImportedProofs.Discv5OnHandshake.RISCV64RecordResult
import ImportedProofs.Discv5OnAddNode.RISCV64DecoderRun
import Equal.Discv5ENRDecodeRISCV64

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view pushState)
open Discv5.NodeAdd.RISCV64 (Kept volatile)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (SystemRegistersAgree IsSystemRegister)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Entry Trace decoderBound)

open SendMessage (Layout)
open OnMessagePacket (childArea callSP retained_outside Retained)
open PacketEncode.RISCV64 (fixedRegs ramView)

set_option maxRecDepth 26000
set_option maxHeartbeats 3100000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : Machine} {p : Placement} {linked : LinkedImage}

theorem record_run (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i (ramView p u))
    (header : (ramView p u).read64 (arena l).base = 10240)
    (arch : l.isa = .riscv64)
    (m : RecordHost l p linked u)
    (even : (sitePC base (resumeSite .decode)).toNat % 2 = 0)
    (aliasFree : ∀ a b, Retained l a → writable l b → p.physical a = p.physical b → a = b) :
    ∃ (x : Lane linked (recordList i) 10240) (t : Machine) (trace : Trace) (cpu : CPU),
      x.start = u ∧ Nonempty (Entry x) ∧ x.s.regs[0] = 0#64 ∧ x.ram = decoderRAM l p ∧
      (∀ j, x.env j = none) ∧ x.Scheduled 0 trace t cpu ∧ Finished x t cpu ∧
      ENRDecode.RISCV64.Retired (x.s.reg 1) x.start trace.steps t ∧
      trace.steps ≤ decoderBound linked ∧ Resume base l q .decode t ∧ fixedRegs t = fixedRegs u ∧
      t.regs.get? .x10 = some (cpu.reg 10) ∧ RecordResult l i (cpu.reg 10) (ramView p t) ∧
      RecordFrame l (ramView p u) (ramView p t) := by
  obtain ⟨x,⟨entry⟩,zeroSlot,rfl,ram,idle,ret,sp,out,back,_,_,_⟩ :=
    record_invocation site v work dec rawAt header m even
  obtain ⟨trace,t,cpu,path,done,retired,bound⟩ := entry.physical idle
  obtain ⟨reg,result⟩ := record_result (x := x) (p := p) v dec.record_size.2 done.live.view out
    (fun a hit => back a (.inr (.inl hit))) done.published
  have stack : (t.regs.get? .x2).map id = some (cpu.reg 2) := done.live.view.regs.gprs 2
  rw [Option.map_id,done.stack,sp] at stack
  have abi : Back x.start t := by
    refine ⟨path.2.2.1.trans ((congrArg some ret).trans site.link.symm),
      stack.trans site.sp.symm,?_,?_,?_,?_,?_,?_⟩
    · have before : (x.start.regs.get? .x26).map id = some (x.s.reg 26) := entry.view.regs.gprs 26
      have after : (t.regs.get? .x26).map id = some (cpu.reg 26) := done.live.view.regs.gprs 26
      rw [Option.map_id,done.kept 26 (by decide)] at after
      rw [Option.map_id] at before
      exact after.trans before.symm
    · have before : (x.start.regs.get? .x19).map id = some (x.s.reg 19) := entry.view.regs.gprs 19
      have after : (t.regs.get? .x19).map id = some (cpu.reg 19) := done.live.view.regs.gprs 19
      rw [Option.map_id,done.kept 19 (by decide)] at after
      rw [Option.map_id] at before
      exact after.trans before.symm
    · have before : (x.start.regs.get? .x9).map id = some (x.s.reg 9) := entry.view.regs.gprs 9
      have after : (t.regs.get? .x9).map id = some (cpu.reg 9) := done.live.view.regs.gprs 9
      rw [Option.map_id,done.kept 9 (by decide)] at after
      rw [Option.map_id] at before
      exact after.trans before.symm
    · have before : (x.start.regs.get? .x18).map id = some (x.s.reg 18) := entry.view.regs.gprs 18
      have after : (t.regs.get? .x18).map id = some (cpu.reg 18) := done.live.view.regs.gprs 18
      rw [Option.map_id,done.kept 18 (by decide)] at after
      rw [Option.map_id] at before
      exact after.trans before.symm
    · have before : (x.start.regs.get? .x21).map id = some (x.s.reg 21) := entry.view.regs.gprs 21
      have after : (t.regs.get? .x21).map id = some (cpu.reg 21) := done.live.view.regs.gprs 21
      rw [Option.map_id,done.kept 21 (by decide)] at after
      rw [Option.map_id] at before
      exact after.trans before.symm
    · have before : (x.start.regs.get? .x20).map id = some (x.s.reg 20) := entry.view.regs.gprs 20
      have after : (t.regs.get? .x20).map id = some (cpu.reg 20) := done.live.view.regs.gprs 20
      rw [Option.map_id,done.kept 20 (by decide)] at after
      rw [Option.map_id] at before
      exact after.trans before.symm
  refine ⟨x,t,trace,cpu,rfl,⟨entry⟩,zeroSlot,ram,idle,path,done,retired,bound,abi.resume arch site,
    Prod.ext ?_ ?_,reg,result,?_⟩
  · have before : (x.start.regs.get? .x3).map id = some (x.s.reg 3) := entry.view.regs.gprs 3
    have after : (t.regs.get? .x3).map id = some (cpu.reg 3) := done.live.view.regs.gprs 3
    rw [Option.map_id,done.live.fixed 3 (.inl rfl)] at after
    rw [Option.map_id] at before
    exact after.trans before.symm
  · have before : (x.start.regs.get? .x4).map id = some (x.s.reg 4) := entry.view.regs.gprs 4
    have after : (t.regs.get? .x4).map id = some (cpu.reg 4) := done.live.view.regs.gprs 4
    rw [Option.map_id,done.live.fixed 4 (.inr rfl)] at after
    rw [Option.map_id] at before
    exact after.trans before.symm
  · intro a h sc pub
    have frame := done.live.frame
    rw [ram] at frame
    refine congrArg (fun z : Option Byte => z.getD 0) (frame (p.physical a) ?_)
    rintro ⟨b,w,e⟩
    have same := aliasFree a b h w e
    subst b
    rcases w with scratch | output | below
    · exact sc scratch
    · exact pub output
    · exact retained_outside (depth := 2064) v (by decide) rfl h below

end Discv5.OnHandshake.RISCV64
