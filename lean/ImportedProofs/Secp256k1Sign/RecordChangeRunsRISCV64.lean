import ImportedProofs.Secp256k1Sign.RecordChangePrepareRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeDispatchRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change

variable {s u : Machine} {p q : Placement} {base : Address}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {m : Arm64.Memory} {saved : StateBytes}

variable {other : Vector UInt8 32} {n : Arm64.Memory} {backup : StateBytes}

structure EntryRun (p : Placement) (base : Address) (s : Machine) (m : Arm64.Memory) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (saved : StateBytes) : Prop where
  entry : Entry p s base
  apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p s (p.physical (stateAddress s + BitVec.ofNat 64 i))
  incoming : Incoming m x sk p s
  valid : req.Valid
  snapshot : Snapshot (stateAt m (stateAddress s)) saved
  writes : [input p s] = req.writes

theorem entry_runs (a : EntryRun p base s m x req sk saved)
    (b : EntryRun q base u n x req other backup)
    (layout : EntryAccess.layout s base = EntryAccess.layout u base) :
    ∃ t v tr, Completed base s t tr ∧ Completed base u v tr ∧
      tr.length ≤ 14504 ∧ t.regs.get? .x10 = v.regs.get? .x10 ∧
    ∃ rc, t.regs.get? .x10 = some rc ∧ v.regs.get? .x10 = some rc ∧
    Decision x req sk (stateAt m (stateAddress s)) saved
      (view p s).byteAt (view p t).byteAt (stateAddress s) rc ∧
    Decision x req other (stateAt n (stateAddress u)) backup
      (view q u).byteAt (view q v).byteAt (stateAddress u) rc := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EntryAccess.Layout → α) := congrArg f layout
  have key := congrArg EntrySet.Entry.key (List.cons.inj (a.writes.trans b.writes.symm)).1
  have keySpan : keyLoan s = keyLoan u :=
    project EntryAccess.Layout.keyLoan
  have valueSpan : valueLoan s = valueLoan u :=
    project EntryAccess.Layout.valueLoan
  have same : SamePublic p q s u := by
    exact ⟨project (·.back),project (·.sp),project (·.root),
      keySpan,valueSpan,key,keys⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := entry_pair a.entry b.entry same
  have first := entry_decision a.entry left a.apart a.incoming a.valid a.snapshot a.writes
  have second := entry_decision b.entry right b.apart b.incoming b.valid b.snapshot b.writes
  obtain ⟨rc,e,f⟩ := first
  obtain ⟨otherCode,d,h⟩ := second
  have agree := Option.some.inj (e.symm.trans (code.trans d))
  subst otherCode
  exact ⟨t,v,tr,left,right,bound,code,rc,e,d,f,h⟩

structure EndpointRun (p : Placement) (base : Address) (s : Machine) (m : Arm64.Memory) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (saved : StateBytes) : Prop where
  entry : SetEndpoint.RISCV64.Entry p s base
  apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p s (p.physical (stateAddress s + BitVec.ofNat 64 i))
  incoming : Incoming m x sk p s
  valid : req.Valid
  snapshot : Snapshot (stateAt m (stateAddress s)) saved
  writes : SetEndpoint.RISCV64.requestedEntries p s = req.writes

theorem endpoint_runs (a : EndpointRun p base s m x req sk saved)
    (b : EndpointRun q base u n x req other backup)
    (layout : EndpointAccess.layout s base = EndpointAccess.layout u base)
    (family : SetEndpoint.RISCV64.family p s = SetEndpoint.RISCV64.family q u)
    (port : SetEndpoint.RISCV64.port p s = SetEndpoint.RISCV64.port q u)
    (placement : SetEndpoint.RISCV64.storePlacement p = SetEndpoint.RISCV64.storePlacement q) :
    ∃ t v tr, SetEndpoint.RISCV64.Completed p base s t tr ∧ SetEndpoint.RISCV64.Completed q base u v tr ∧
      tr.length ≤ 29089 ∧ t.regs.get? .x10 = v.regs.get? .x10 ∧
    ∃ rc, t.regs.get? .x10 = some rc ∧ v.regs.get? .x10 = some rc ∧
    Decision x req sk (stateAt m (stateAddress s)) saved
      (view p s).byteAt (view p t).byteAt (stateAddress s) rc ∧
    Decision x req other (stateAt n (stateAddress u)) backup
      (view q u).byteAt (view q v).byteAt (stateAddress u) rc := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EndpointAccess.Layout → α) := congrArg f layout
  have same : SetEndpoint.RISCV64.SamePublic p q s u := by
    exact ⟨project (·.back),project (·.sp),project (·.root),project (·.endpoint),
      family,port,keys,placement⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := endpoint_pair a.entry b.entry same
  have first := endpoint_decision a.entry left a.apart a.incoming a.valid a.snapshot a.writes
  have second := endpoint_decision b.entry right b.apart b.incoming b.valid b.snapshot b.writes
  obtain ⟨rc,e,f⟩ := first
  obtain ⟨otherCode,d,h⟩ := second
  have agree := Option.some.inj (e.symm.trans (code.trans d))
  subst otherCode
  exact ⟨t,v,tr,left,right,bound,code,rc,e,d,f,h⟩

end Discv5.RecordChange.RISCV64
