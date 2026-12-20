import ImportedProofs.Secp256k1Sign.RecordChangeOpeningRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAdvanceRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local irreducible] toEndpoint toEntry

open Discv5.Baseline (Address)


structure SameCall (s u : CPU) : Prop where
  pc : s.pc = u.pc
  stack : s.reg 2 = u.reg 2
  scratch : s.reg 10 = u.reg 10
  root : rootPtr s = rootPtr u
  event : s.reg 11 = u.reg 11

variable {layout otherLayout : TranslatedMemory} {p : Placement} {c : Copy.RISCV64.Placement}
    {s t u v : CPU} {m n k d l w out : RegisterMachine} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {live keep : Address → Prop} {e : EntrySet.Entry}
    {snapshot : List Copy.RISCV64.Access}

theorem SameCall.save (eq : SameCall s u)
    (a : Opening layout p c s m x req sk live)
    (b : Opening otherLayout p c u d x req other keep) :
    ∃ n l tr, Saved c s m n tr ∧ Saved c u d l tr :=
  save_pair a.save b.save eq.pc eq.stack eq.scratch eq.root

structure EntryTransit (layout : TranslatedMemory) (p : Placement)
    (s t : CPU) (n k : RegisterMachine) (live : Address → Prop) : Prop where
  mapped : VirtualState layout n t
  frame : Retained live (view p n).byteAt (view p k).byteAt
  mapping : VirtualState layout k (toEntry s.pc t)
  platform : Boundary p k (s.pc + relative .entry)
  separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p k (p.physical (stateAddress k + BitVec.ofNat 64 i))

structure EntryRound (p : Placement) (s t : CPU) (k out : RegisterMachine)
    (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32) (rc : Addr)
    (tr : List EntrySet.RISCV64.Access) : Prop where
  start : AfterSave s t x (.entry e) sk
  entered : EntryRun p (s.pc + relative .entry) k s.mem x (.entry e) sk (window t.mem.read8 (t.reg 19))
  run : Completed (s.pc + relative .entry) k out tr
  status : out.regs.get? .x10 = some rc
  decision : Decision x (.entry e) sk (stateAt s.mem (stateAddress k)) (window t.mem.read8 (t.reg 19))
    (view p k).byteAt (view p out).byteAt (stateAddress k) rc

theorem entry_rounds (eq : SameCall s u)
    (a : EntryLoan layout p c s m x e sk live)
    (b : EntryLoan otherLayout p c u d x e other keep)
    (left : Saved c s m n snapshot) (right : Saved c u d l snapshot)
    (one : EntryTransit layout p s t n k live)
    (two : EntryTransit otherLayout p u v l w keep) :
    ∃ out last rc tr,
      EntryRound p s t k out x e sk rc tr ∧
      EntryRound p u v w last x e other rc tr ∧ tr.length ≤ 14504 := by
  obtain ⟨h,shape,first⟩ := a.ready left one.mapped one.frame one.mapping one.platform one.separate
  obtain ⟨g,site,second⟩ := b.ready right two.mapped two.frame two.mapping two.platform two.separate
  have entryEq : EntryAccess.layout k (s.pc + relative .entry) =
      EntryAccess.layout w (u.pc + relative .entry) := by
    rw [shape,site,entrySite,entrySite,frameSP,frameSP,eq.pc,eq.stack,eq.root,eq.event]
  have paired := second
  rw [← eq.pc] at paired entryEq
  obtain ⟨y,z,tr,r1,r2,bound,_,rc,status1,status2,d1,d2⟩ :=
    entry_runs first paired entryEq
  rw [eq.pc] at r2
  exact ⟨y,z,rc,tr,⟨h,first,r1,status1,d1⟩,⟨g,second,r2,status2,d2⟩,bound⟩

theorem EntryRound.returned {rc tr}
    (a : EntryRound p s t k out x e sk rc tr)
    (one : VirtualState layout k (toEntry s.pc t)) (two : VirtualState layout out v) :
    SetterReturn s.pc false t v ∧
    Decision x (.entry e) sk (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s))
      (view p k).byteAt (view p out).byteAt (v.reg 18) (v.reg 10) := by
  have tag : kind t ≠ 4#64 := by
    have evt := a.start.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  obtain ⟨ret,addr⟩ := entry_returned t s.pc a.start.pc tag one two a.entered.entry a.run
  have status := two.regs.gprs 10
  rw [show readGpr out 10 = (out.regs.get? .x10).map id from rfl,Option.map_id,id_eq,a.status] at status
  have d := a.decision
  rw [addr,a.start.regs.2.2.2.2,Option.some.inj status] at d
  refine ⟨ret,?_⟩
  rw [← a.start.regs.2.2.2.1,← ret.pointers.root]
  exact d

structure EndpointTransit (layout : TranslatedMemory) (p : Placement)
    (s t : CPU) (n k : RegisterMachine) (live : Address → Prop) : Prop where
  mapped : VirtualState layout n t
  frame : Retained live (view p n).byteAt (view p k).byteAt
  mapping : VirtualState layout k (toEndpoint s.pc t)
  platform : SetEndpoint.RISCV64.Boundary p k (s.pc + relative .endpoint)
  separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p k (p.physical (stateAddress k + BitVec.ofNat 64 i))

structure EndpointRound (p : Placement) (s t : CPU) (k out : RegisterMachine)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (rc : Addr)
    (tr : List SetEndpoint.RISCV64.Event) : Prop where
  start : AfterSave s t x req sk
  entered : EndpointRun p (s.pc + relative .endpoint) k s.mem x req sk (window t.mem.read8 (t.reg 19))
  run : SetEndpoint.RISCV64.Completed p (s.pc + relative .endpoint) k out tr
  status : out.regs.get? .x10 = some rc
  decision : Decision x req sk (stateAt s.mem (stateAddress k)) (window t.mem.read8 (t.reg 19))
    (view p k).byteAt (view p out).byteAt (stateAddress k) rc

theorem endpoint_rounds (eq : SameCall s u)
    (a : EndpointLoan layout p c s m x req sk live)
    (b : EndpointLoan otherLayout p c u d x req other keep)
    (left : Saved c s m n snapshot) (right : Saved c u d l snapshot)
    (one : EndpointTransit layout p s t n k live)
    (two : EndpointTransit otherLayout p u v l w keep) :
    ∃ out last rc tr,
      EndpointRound p s t k out x req sk rc tr ∧
      EndpointRound p u v w last x req other rc tr ∧ tr.length ≤ 29089 := by
  obtain ⟨h,shape,hh,first⟩ := a.ready left one.mapped one.frame one.mapping one.platform one.separate
  obtain ⟨g,site,gg,second⟩ := b.ready right two.mapped two.frame two.mapping two.platform two.separate
  have entryEq : EndpointAccess.layout k (s.pc + relative .endpoint) =
      EndpointAccess.layout w (u.pc + relative .endpoint) := by
    rw [shape,site,endpointSite,endpointSite,frameSP,frameSP,eq.pc,eq.stack,eq.root,eq.event]
  have paired := second
  rw [← eq.pc] at paired entryEq
  have headerEq := Prod.mk.inj (hh.trans gg.symm)
  obtain ⟨y,z,tr,r1,r2,bound,_,rc,status1,status2,d1,d2⟩ :=
    endpoint_runs first paired entryEq headerEq.1 headerEq.2 rfl
  rw [eq.pc] at r2
  exact ⟨y,z,rc,tr,⟨h,first,r1,status1,d1⟩,⟨g,second,r2,status2,d2⟩,bound⟩

theorem EndpointRound.returned {rc tr}
    (a : EndpointRound p s t k out x req sk rc tr)
    (endpoint : req.endpoint = true)
    (one : VirtualState layout k (toEndpoint s.pc t)) (two : VirtualState layout out v) :
    SetterReturn s.pc true t v ∧
    Decision x req sk (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s))
      (view p k).byteAt (view p out).byteAt (v.reg 18) (v.reg 10) := by
  have tag : kind t = 4#64 := by
    have evt := a.start.event
    cases evt with
    | entry => contradiction
    | endpoint tag => exact tag
  obtain ⟨ret,addr⟩ := endpoint_returned t s.pc a.start.pc tag one two a.entered.entry a.run
  have status := two.regs.gprs 10
  rw [show readGpr out 10 = (out.regs.get? .x10).map id from rfl,Option.map_id,id_eq,a.status] at status
  have d := a.decision
  rw [addr,a.start.regs.2.2.2.2,Option.some.inj status] at d
  refine ⟨ret,?_⟩
  rw [← a.start.regs.2.2.2.1,← ret.pointers.root]
  exact d

end Discv5.RecordChange.RISCV64
