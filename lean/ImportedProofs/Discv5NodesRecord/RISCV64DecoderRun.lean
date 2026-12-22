import Proofs.Discv5NodesRecordRISCV64ScanLoop
import ImportedProofs.Discv5NodesRecord.RISCV64Invocation
import Equal.Discv5ENRDecodeRISCV64

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view pushState)
open Discv5.NodeAdd.RISCV64 (Kept volatile)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (SystemRegistersAgree IsSystemRegister)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Entry Trace decoderBound)

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

structure DecodeResume {l : Layout} (desc : Descriptor l) (p : Placement) (base : Address) (s t : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC base 60)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  work : t.regs.get? .x26 = some l.workspace.base
  record : t.regs.get? .x20 = some l.record.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  spareReady : Available t
  temps : ∃ a b c, t.regs.get? .x12 = some a ∧ t.regs.get? .x13 = some b ∧ t.regs.get? .x14 = some c
  bytes : RecordAt (recordView l (view p t).byteAt) desc.wire
  result : ∃ status, t.regs.get? .x10 = some status ∧
    Decoded desc.wire status (atBase (view p t) l.output.base)
  frame : ∀ addr : Address, (∀ a, l.record.Contains a → addr ≠ p.physical a) →
    ¬decoderRAM l p addr → t.mem[addr.toNat]? = (pushState p s base 13).mem[addr.toNat]?

variable {l : Layout} {desc : Descriptor l} {p : Placement} {base : Address} {s u t : Machine} {linked : LinkedImage}

private theorem system_class (r : Register) (fixed : volatile r = false)
    (a : r ≠ .x3) (b : r ≠ .x4) : IsSystemRegister r := by
  cases r <;> first | contradiction | decide

private theorem actual_kept {x : Lane linked (recordList desc) 10240} {cpu : CPU}
    (entry : Entry x) (done : Finished x t cpu) : Kept x.start t := by
  have fx := done.live.effects
  refine ⟨?_,fx.tags,fx.output,fx.counter,fx.choice⟩
  intro r fixed
  by_cases a : r = .x3
  · subst r
    have post : (t.regs.get? .x3).map id = some (cpu.reg 3) := done.live.view.regs.gprs 3
    have pre : (x.start.regs.get? .x3).map id = some (x.s.reg 3) := entry.view.regs.gprs 3
    rw [Option.map_id,done.live.fixed 3 (.inl rfl)] at post
    rw [Option.map_id] at pre
    exact post.trans pre.symm
  by_cases b : r = .x4
  · subst r
    have post : (t.regs.get? .x4).map id = some (cpu.reg 4) := done.live.view.regs.gprs 4
    have pre : (x.start.regs.get? .x4).map id = some (x.s.reg 4) := entry.view.regs.gprs 4
    rw [Option.map_id,done.live.fixed 4 (.inr rfl)] at post
    rw [Option.map_id] at pre
    exact post.trans pre.symm
  exact done.live.system r (system_class r fixed a b)

structure Mapping {l : Layout} (desc : Descriptor l) (p : Placement) (base : Address)
    {linked : LinkedImage} (x : Lane linked (recordList desc) 10240) : Prop where
  ret : x.s.reg 1 = sitePC base 60
  sp : x.s.reg 2 = l.childSP
  out : x.s.reg 12 = l.output.base
  back : ∀ a, writable l a → x.layout.observed a ∧ x.layout.backing a = p.physical a

theorem decoder_resume {x : Lane linked (recordList desc) 10240} {cpu : CPU} {trace : Trace}
    (site : DecodeSite desc p base s x.start) (v : l.Valid)
    (small : desc.wire.size ≤ 300) (loan : DecodeLoad l p base s linked)
    (entry : Entry x) (ram : x.ram = decoderRAM l p) (mapping : Mapping desc p base x)
    (path : x.Scheduled 0 trace t cpu) (done : Finished x t cpu) : DecodeResume desc p base s t := by
  obtain ⟨ret,sp,out,back⟩ := mapping
  have f := done.live.frame
  rw [ram] at f
  have stable : Live p x.start t := ⟨actual_kept entry done,
    ⟨fun a k => f a (fun r => k (loan.ordinary a r)),f.present⟩⟩
  have live : Live p s t := ⟨site.live.1.trans stable.1,site.live.2.trans stable.2⟩
  obtain ⟨reg,result⟩ := decoder_result (x := x) (p := p) v small done.live.view out
    (fun a hit => back a (.inr (.inl hit))) done.published
  have stack : (t.regs.get? .x2).map id = some (cpu.reg 2) := done.live.view.regs.gprs 2
  rw [Option.map_id,done.stack,sp] at stack
  have workspace : (t.regs.get? .x26).map id = some (cpu.reg 26) := done.live.view.regs.gprs 26
  have record : (t.regs.get? .x20).map id = some (cpu.reg 20) := done.live.view.regs.gprs 20
  have beforeW : (x.start.regs.get? .x26).map id = some (x.s.reg 26) := entry.view.regs.gprs 26
  have beforeR : (x.start.regs.get? .x20).map id = some (x.s.reg 20) := entry.view.regs.gprs 20
  rw [Option.map_id,done.kept 26 (by decide)] at workspace
  rw [Option.map_id,done.kept 20 (by decide)] at record
  rw [Option.map_id,site.work] at beforeW
  rw [Option.map_id,site.record] at beforeR
  have req : (t.regs.get? .x18).map id = some (cpu.reg 18) := done.live.view.regs.gprs 18
  have look : (t.regs.get? .x19).map id = some (cpu.reg 19) := done.live.view.regs.gprs 19
  have br : (x.start.regs.get? .x18).map id = some (x.s.reg 18) := entry.view.regs.gprs 18
  have bl : (x.start.regs.get? .x19).map id = some (x.s.reg 19) := entry.view.regs.gprs 19
  rw [Option.map_id,done.kept 18 (by decide)] at req
  rw [Option.map_id,done.kept 19 (by decide)] at look
  rw [Option.map_id,site.request] at br
  rw [Option.map_id,site.lookup] at bl
  have x12 : (t.regs.get? .x12).map id = some (cpu.reg 12) := done.live.view.regs.gprs 12
  have x13 : (t.regs.get? .x13).map id = some (cpu.reg 13) := done.live.view.regs.gprs 13
  have x14 : (t.regs.get? .x14).map id = some (cpu.reg 14) := done.live.view.regs.gprs 14
  simp only [Option.map_id,id_eq] at x12 x13 x14
  have ready : Available t := by
    have x8 : (t.regs.get? .x8).map id = some (cpu.reg 8) := done.live.view.regs.gprs 8
    have x9 : (t.regs.get? .x9).map id = some (cpu.reg 9) := done.live.view.regs.gprs 9
    have x21 : (t.regs.get? .x21).map id = some (cpu.reg 21) := done.live.view.regs.gprs 21
    have x22 : (t.regs.get? .x22).map id = some (cpu.reg 22) := done.live.view.regs.gprs 22
    have x23 : (t.regs.get? .x23).map id = some (cpu.reg 23) := done.live.view.regs.gprs 23
    have x24 : (t.regs.get? .x24).map id = some (cpu.reg 24) := done.live.view.regs.gprs 24
    have x25 : (t.regs.get? .x25).map id = some (cpu.reg 25) := done.live.view.regs.gprs 25
    have x27 : (t.regs.get? .x27).map id = some (cpu.reg 27) := done.live.view.regs.gprs 27
    simp only [Option.map_id,id_eq] at x8 x9 x21 x22 x23 x24 x25 x27
    unfold Available spare
    rw [x13,x14,x8,x9,x21,x22,x23,x24,x25,x27]
    simp
  refine ⟨path.2.2.1.trans (congrArg some ret),live,
    stack,workspace.trans beforeW.symm,record.trans beforeR.symm,
    req.trans br.symm,look.trans bl.symm,ready,⟨_,_,_,x12,x13,x14⟩,?_,⟨_,reg,result⟩,?_⟩
  · apply record_preserved site.bytes v small
    intro a hit
    have away : ¬decoderRAM l p (p.physical a) := loan.recordApart a hit
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) (f _ away)
  · intro addr away keep
    exact (f addr keep).trans (site.frame addr away (fun a hit eq => keep ⟨a,.inl hit,eq⟩))

theorem decoder_run (site : DecodeSite desc p base s u) (v : l.Valid) (h : HeaderEntry l p s base)
    (small : desc.wire.size ≤ 300) (loan : DecodeLoad l p base s linked) :
    ∃ (x : Lane linked (recordList desc) 10240) (t : Machine) (trace : Trace) (cpu : CPU),
      x.start = u ∧ Nonempty (Entry x) ∧ x.s.regs[0] = 0#64 ∧ x.ram = decoderRAM l p ∧ (∀ i, x.env i = none) ∧
      Mapping desc p base x ∧ x.Scheduled 0 trace t cpu ∧ Finished x t cpu ∧ trace.steps ≤ decoderBound linked ∧
      DecodeResume desc p base s t := by
  obtain ⟨x,⟨entry⟩,zeroSlot,rfl,ram,idle,ret,sp,out,back,_,_,_⟩ := decoder_invocation site v h small loan
  obtain ⟨trace,t,cpu,path,done,bound⟩ := entry.complete 0
  have mapping : Mapping desc p base x := ⟨ret,sp,out,back⟩
  exact ⟨x,t,trace,cpu,rfl,⟨entry⟩,zeroSlot,ram,idle,mapping,path,done,bound,
    decoder_resume site v small loan entry ram mapping path done⟩

end Discv5.NodesRecord.RISCV64
