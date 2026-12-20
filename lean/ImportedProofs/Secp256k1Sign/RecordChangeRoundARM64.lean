import ImportedProofs.Secp256k1Sign.RecordChangeOpeningARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAdvanceARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint


structure SameCall (s u : State) : Prop where
  pc : s.pc = u.pc
  stack : s.sp = u.sp
  scratch : s.readReg64 .x0 = u.readReg64 .x0
  root : rootPtr s = rootPtr u
  event : s.readReg64 .x1 = u.readReg64 .x1

variable {s t u v : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry}

structure EntryRound (s t v : State) (x : Input) (e : EntrySet.Entry)
    (sk : Vector UInt8 32) (snapshot : List Copy.ARM64.Observation) (tr : List Event) : Prop where
  save : Saved s t snapshot
  start : AfterSave s t x (.entry e) sk
  entered : EntryRun (toEntry t) s.mem x (.entry e) sk (window t.mem.read8 (t.readReg64 .x21))
  run : Completed (toEntry t) v tr
  returned : SetterReturn s.pc false t v
  decision : Decision x (.entry e) sk (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s))
    (toEntry t).mem.read8 v.mem.read8 (v.readReg64 .x20) (v.readReg64 .x0)

private theorem entry_round {snapshot tr}
    (a : EntryLoan s x e sk live) (save : Saved s t snapshot)
    (h : AfterSave s t x (.entry e) sk)
    (entered : EntryRun (toEntry t) s.mem x (.entry e) sk (window t.mem.read8 (t.readReg64 .x21)))
    (run : Completed (toEntry t) v tr)
    (d : Decision x (.entry e) sk (stateAt s.mem (stateAddress (toEntry t))) (window t.mem.read8 (t.readReg64 .x21))
      (toEntry t).mem.read8 v.mem.read8 (stateAddress (toEntry t)) (v.readReg64 .x0)) :
    EntryRound s t v x e sk snapshot tr := by
  have tag : kind t ≠ 4#64 := by
    have evt := h.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  have resident := (a.start save).2
  have read := resident.canRead a.read
  rw [← h.regs.2.2.2.1] at read
  have key := resident.canRead a.key
  rw [← h.regs.2.2.2.1] at key
  have value := resident.canRead a.value
  rw [← h.regs.2.2.2.1] at value
  obtain ⟨ret,addr⟩ := entry_returned t s.pc h.pc tag read key value entered.entry run
  refine ⟨save,h,entered,run,ret,?_⟩
  rw [addr,h.regs.2.2.2.2.2] at d
  rw [← h.regs.2.2.2.2.1,← ret.pointers.root]
  exact d

theorem entry_rounds (eq : SameCall s u)
    (a : EntryLoan s x e sk live)
    (b : EntryLoan u x e other keep) :
    ∃ t v out last snapshot tr,
      EntryRound s t out x e sk snapshot tr ∧
      EntryRound u v last x e other snapshot tr ∧
      tr.length ≤ 6500 ∧ out.readReg64 .x0 = last.readReg64 .x0 := by
  obtain ⟨t,v,snapshot,left,right⟩ := save_pair a.save b.save eq.pc eq.stack eq.scratch eq.root
  obtain ⟨h,one,first⟩ := a.ready left
  obtain ⟨k,two,second⟩ := b.ready right
  have shape : EntryAccess.layout (toEntry t) = EntryAccess.layout (toEntry v) := by
    rw [one,two,entrySite,entrySite,eq.pc,eq.stack,eq.root,eq.event]
  obtain ⟨out,last,tr,l,r,bound,status,d1,d2⟩ := entry_runs first second shape
  exact ⟨t,v,out,last,snapshot,tr,entry_round a left h first l d1,
    entry_round b right k second r d2,bound,status⟩

structure EndpointRound (s t v : State) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (snapshot : List Copy.ARM64.Observation) (tr : List SetEndpoint.ARM64.Event) : Prop where
  save : Saved s t snapshot
  start : AfterSave s t x req sk
  entered : EndpointRun (toEndpoint t) s.mem x req sk (window t.mem.read8 (t.readReg64 .x21))
  run : SetEndpoint.ARM64.Completed (toEndpoint t) v tr
  returned : SetterReturn s.pc true t v
  decision : Decision x req sk (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s))
    (toEndpoint t).mem.read8 v.mem.read8 (v.readReg64 .x20) (v.readReg64 .x0)

private theorem endpoint_round {snapshot tr}
    (a : EndpointLoan s x req sk live) (save : Saved s t snapshot)
    (h : AfterSave s t x req sk)
    (entered : EndpointRun (toEndpoint t) s.mem x req sk (window t.mem.read8 (t.readReg64 .x21)))
    (run : SetEndpoint.ARM64.Completed (toEndpoint t) v tr)
    (d : Decision x req sk (stateAt s.mem (stateAddress (toEndpoint t))) (window t.mem.read8 (t.readReg64 .x21))
      (toEndpoint t).mem.read8 v.mem.read8 (stateAddress (toEndpoint t)) (v.readReg64 .x0)) :
    EndpointRound s t v x req sk snapshot tr := by
  have tag : kind t = 4#64 := by
    have evt := h.event
    have endpoint := a.endpoint
    cases evt with
    | entry => contradiction
    | endpoint tag => exact tag
  have resident := (a.start save).2
  have read := resident.canRead a.read
  rw [← h.regs.2.2.2.1] at read
  obtain ⟨ret,addr⟩ := endpoint_returned t s.pc h.pc tag read entered.entry run
  refine ⟨save,h,entered,run,ret,?_⟩
  rw [addr,h.regs.2.2.2.2.2] at d
  rw [← h.regs.2.2.2.2.1,← ret.pointers.root]
  exact d

theorem endpoint_rounds (eq : SameCall s u)
    (a : EndpointLoan s x req sk live)
    (b : EndpointLoan u x req other keep) :
    ∃ t v out last snapshot tr,
      EndpointRound s t out x req sk snapshot tr ∧
      EndpointRound u v last x req other snapshot tr ∧
      tr.length ≤ 13200 ∧ out.readReg64 .x0 = last.readReg64 .x0 := by
  obtain ⟨t,v,snapshot,left,right⟩ := save_pair a.save b.save eq.pc eq.stack eq.scratch eq.root
  obtain ⟨h,one,hh,first⟩ := a.ready left
  obtain ⟨k,two,kk,second⟩ := b.ready right
  have shape : EndpointAccess.layout (toEndpoint t) = EndpointAccess.layout (toEndpoint v) := by
    rw [one,two,endpointSite,endpointSite,eq.pc,eq.stack,eq.root,eq.event]
  have headerEq := Prod.mk.inj (hh.trans kk.symm)
  obtain ⟨out,last,tr,l,r,bound,status,d1,d2⟩ := endpoint_runs first second shape headerEq.1 headerEq.2
  exact ⟨t,v,out,last,snapshot,tr,endpoint_round a left h first l d1,
    endpoint_round b right k second r d2,bound,status⟩

end Discv5.RecordChange.ARM64
