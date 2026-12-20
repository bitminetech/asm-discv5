import ImportedProofs.Secp256k1Sign.RecordChangePrepareX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeDispatchX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change

variable {s u : Cpu} {g k : Grants}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {m : Arm64.Memory} {saved : StateBytes}

variable {other : Vector UInt8 32} {n : Arm64.Memory} {backup : StateBytes}

structure EntryRun (g : Grants) (s : Cpu) (m : Arm64.Memory) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (saved : StateBytes) : Prop where
  entry : Entry g s
  fits : (stateAddress s).toNat + 2096 ≤ 2^64
  apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i)
  incoming : Incoming m x sk s
  valid : req.Valid
  snapshot : Snapshot (stateAt m (stateAddress s)) saved
  writes : [input s] = req.writes

theorem entry_runs (a : EntryRun g s m x req sk saved)
    (b : EntryRun k u n x req other backup)
    (layout : EntryAccess.layout s = EntryAccess.layout u) :
    ∃ t v tr, Completed s t tr ∧ Completed u v tr ∧
      tr.length ≤ 6500 ∧ t.regs.rax = v.regs.rax ∧
    Decision x req sk (stateAt m (stateAddress s)) saved
      s.mem.read t.mem.read (stateAddress s) t.regs.rax ∧
    Decision x req other (stateAt n (stateAddress u)) backup
      u.mem.read v.mem.read (stateAddress u) v.regs.rax := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EntryAccess.Layout → α) := congrArg f layout
  have key := congrArg EntrySet.Entry.key (List.cons.inj (a.writes.trans b.writes.symm)).1
  have keySpan : keyLoan s = keyLoan u :=
    project EntryAccess.Layout.keyLoan
  have valueSpan : valueLoan s = valueLoan u :=
    project EntryAccess.Layout.valueLoan
  have same : SamePublic s u := by
    exact ⟨project (·.ip),project (·.sp),project (·.back),project (·.root),
      keySpan,valueSpan,key,keys⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := entry_pair a.entry b.entry same
  have first := entry_decision a.entry left a.fits a.apart a.incoming a.valid a.snapshot a.writes
  have second := entry_decision b.entry right b.fits b.apart b.incoming b.valid b.snapshot b.writes
  exact ⟨t,v,tr,left,right,bound,code,first,second⟩

structure EndpointRun (g : Grants) (s : Cpu) (m : Arm64.Memory) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (saved : StateBytes) : Prop where
  entry : SetEndpoint.X86_64.Entry g s
  fits : (stateAddress s).toNat + 2096 ≤ 2^64
  apart : ∀ i < 2096, ¬(SetEndpoint.X86_64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i)
  incoming : Incoming m x sk s
  valid : req.Valid
  snapshot : Snapshot (stateAt m (stateAddress s)) saved
  writes : SetEndpoint.X86_64.requestedEntries s = req.writes

theorem endpoint_runs (a : EndpointRun g s m x req sk saved)
    (b : EndpointRun k u n x req other backup)
    (layout : EndpointAccess.layout s = EndpointAccess.layout u)
    (family : SetEndpoint.X86_64.family s = SetEndpoint.X86_64.family u)
    (port : SetEndpoint.X86_64.port s = SetEndpoint.X86_64.port u) :
    ∃ t v tr, SetEndpoint.X86_64.Completed g s t tr ∧ SetEndpoint.X86_64.Completed k u v tr ∧
      tr.length ≤ 13200 ∧ t.regs.rax = v.regs.rax ∧
    Decision x req sk (stateAt m (stateAddress s)) saved
      s.mem.read t.mem.read (stateAddress s) t.regs.rax ∧
    Decision x req other (stateAt n (stateAddress u)) backup
      u.mem.read v.mem.read (stateAddress u) v.regs.rax := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EndpointAccess.Layout → α) := congrArg f layout
  have same : SetEndpoint.X86_64.SamePublic s u := by
    exact ⟨⟨project (·.ip),project (·.sp),project (·.root),project (·.endpoint),keys⟩,
      family,port,project (·.back)⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := endpoint_pair a.entry b.entry same
  have first := endpoint_decision a.entry left a.fits a.apart a.incoming a.valid a.snapshot a.writes
  have second := endpoint_decision b.entry right b.fits b.apart b.incoming b.valid b.snapshot b.writes
  exact ⟨t,v,tr,left,right,bound,code,first,second⟩

end Discv5.RecordChange.X86_64
