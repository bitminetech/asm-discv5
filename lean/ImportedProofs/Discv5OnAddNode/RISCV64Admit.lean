import ImportedProofs.Discv5OnAddNode.RISCV64Reject
import Proofs.Discv5OnAddNodeRISCV64NodeArgs

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack savedGpr pushState OwnsPhysical)
open Discv5.NodeAdd.RISCV64 (Kept branchState tableView recordBase enrBase continuation)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

structure Admitted (l : Layout) (p : Placement) (base : Address) (s t : Machine)
    (r : ENRDecode.CheckedRecord) : Prop where
  selected : accepted l.wire = some r
  site : NodeSite l p t (childPC base .addNode)
  raw : RecordAt (atBase (view p t) (recordBase t)) l.wire
  published : Published (atBase (view p t) (enrBase t)) r
  table : TableSame (tableView p t) (tableView p s)
  ret : continuation t = sitePC base 49
  keep : Retained l p base s t
  live : Live p s t
  outer : ∀ a : Address, Away l p a → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {l : Layout} {p : Placement} {base : Address} {s u : Machine}
    {linked : LinkedImage} {x : Lane linked (recordList l) 10240} {cpu : CPU}

private theorem populated (done : Finished x u cpu) : ∀ i < 13, ∃ value, savedGpr u i = some value := by
  intro i hi
  have cast_id {z : Option Address} {v : Address} (eq : z.map id = some v) : z = some v := by
    rwa [Option.map_id] at eq
  match i with
  | 0 => exact ⟨cpu.reg 1,cast_id (done.live.view.regs.gprs 1)⟩
  | 1 => exact ⟨cpu.reg 8,cast_id (done.live.view.regs.gprs 8)⟩
  | 2 => exact ⟨cpu.reg 9,cast_id (done.live.view.regs.gprs 9)⟩
  | 3 => exact ⟨cpu.reg 18,cast_id (done.live.view.regs.gprs 18)⟩
  | 4 => exact ⟨cpu.reg 19,cast_id (done.live.view.regs.gprs 19)⟩
  | 5 => exact ⟨cpu.reg 20,cast_id (done.live.view.regs.gprs 20)⟩
  | 6 => exact ⟨cpu.reg 21,cast_id (done.live.view.regs.gprs 21)⟩
  | 7 => exact ⟨cpu.reg 22,cast_id (done.live.view.regs.gprs 22)⟩
  | 8 => exact ⟨cpu.reg 23,cast_id (done.live.view.regs.gprs 23)⟩
  | 9 => exact ⟨cpu.reg 24,cast_id (done.live.view.regs.gprs 24)⟩
  | 10 => exact ⟨cpu.reg 25,cast_id (done.live.view.regs.gprs 25)⟩
  | 11 => exact ⟨cpu.reg 26,cast_id (done.live.view.regs.gprs 26)⟩
  | 12 => exact ⟨cpu.reg 27,cast_id (done.live.view.regs.gprs 27)⟩
  | _ + 13 => omega

theorem admit (post : DecodeResume l p base s u) (done : Finished x u cpu)
    (v : l.Valid) (h : HeaderEntry l p s base)
    (loan : ReturnLoad l p base s) (load : NodeLoad l p s base) (zero : u.regs.get? .x10 = some 0#64) :
    ∃ r t, BodyReplay base (link s) u (selectTrace base ++ nodeTrace base) t ∧
      Admitted l p base s t r := by
  obtain ⟨status,reg,result⟩ := post.result
  have eq : status = 0#64 := Option.some.inj (reg.symm.trans zero)
  obtain ⟨r,ok,pub⟩ := result.admit eq
  obtain ⟨path,kept,pc⟩ := select_run (post.region v h loan) post.pc zero
  rw [statusTarget,if_pos rfl] at pc
  let b := tested base 0 u
  have work : b.regs.get? .x26 = some l.workspace.base := by
    unfold b tested branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),post.work]
  have record : b.regs.get? .x19 = some l.record.base := by
    unfold b tested branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),post.record]
  have ready (t : Machine) (stable : Kept b t) (mem : t.mem = b.mem) : Ready p t base (link s) :=
    post.region v h loan t (kept.trans stable) mem
  obtain ⟨call,stable⟩ := send_node (l := l) ready pc work record load.aligned
  let t := nodeArgs l base u
  have mem : t.mem = u.mem := rfl
  have live : Live p s t := ⟨post.live.1.trans (kept.trans stable),post.live.2.trans (.same mem)⟩
  obtain ⟨entry,a0,a1,a2,sp,lr⟩ := args_registers l base u post.sp
  have ext : Extends u t := args_present l base u
  have a3 : (u.regs.get? .x13).map id = some (cpu.reg 13) := done.live.view.regs.gprs 13
  have a4 : (u.regs.get? .x14).map id = some (cpu.reg 14) := done.live.view.regs.gprs 14
  rw [Option.map_id] at a3 a4
  obtain ⟨v3,r3⟩ := ext .x13 ⟨_,a3⟩
  obtain ⟨v4,r4⟩ := ext .x14 ⟨_,a4⟩
  have unchanged (a : Address) (hit : l.context.Contains a ∨ l.stateRegion.Contains a) :
      (view p t).byteAt a = (view p s).byteAt a := by
    have sep := load.apart a hit
    have saved : ¬OwnsPhysical p s (p.physical a) := by
      rintro ⟨addr,inside,eq⟩
      have st : stack s = l.saved := by rw [stack,h.sp,Layout.saved,h.target]; rfl
      rw [st] at inside
      exact sep addr (.inr (.inr (.inr ((Layout.stack_partition v).1.2 addr inside)))) eq
    have decoder : ¬decoderRAM l p (p.physical a) := by
      rintro ⟨addr,d|o|k,eq⟩
      · exact sep addr (.inr (.inl d)) eq
      · exact sep addr (.inr (.inr (.inl o))) eq
      · exact sep addr (.inr (.inr (.inr ((Layout.stack_partition v).2.2.1.2 addr k)))) eq
    have cells := (post.frame _ (fun addr h => sep addr (.inl h)) decoder).trans
      ((setup h.save).2.outside _ saved)
    exact congrArg (fun val : Option (BitVec 8) => val.getD 0) cells
  have raw : RecordAt (atBase (view p t) (recordBase t)) l.wire := by
    rw [show recordBase t = l.record.base by simp [recordBase,show t.regs.get? .x12 = _ from a2]]
    exact post.bytes
  obtain ⟨site,table⟩ := load.at_call v h live entry a0 a1 a2 sp lr ⟨_,_,r3,r4⟩
    (ext.saved (populated done)) (post.outer v h) raw (valid_length ok).2 unchanged
  refine ⟨r,t,path.append call,ok,site,raw,?_,table,?_,⟨(post.retained v).cells⟩,live,post.outer v h⟩
  · rw [show enrBase t = l.output.base by simp [enrBase,site.x11]]
    exact pub
  · simp [continuation,show t.regs.get? .x1 = _ from lr]

end Discv5.OnAddNode.RISCV64
