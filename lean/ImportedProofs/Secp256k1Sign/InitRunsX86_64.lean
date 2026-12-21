import ImportedProofs.Secp256k1Sign.InitPayloadX86_64

namespace Discv5.Init.X86_64

open Discv5.RecordChange.X86_64
open Discv5.Baseline (Address)
open Discv5.EntrySet.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input)

variable {s u : Cpu} {g k : Grants}
variable {x : Input} {ws : List EntrySet.Entry} {sk : Vector UInt8 32} {m : Arm64.Memory}

variable {other : Vector UInt8 32} {n : Arm64.Memory}

structure EntryCall (g : Grants) (s : Cpu) (m : Arm64.Memory) (x : Input) (ws : List EntrySet.Entry)
    (sk : Vector UInt8 32) : Prop where
  entry : Entry g s
  incoming : Incoming m x sk s
  writes : [input s] = ws

theorem EntryCall.pair (a : EntryCall g s m x ws sk)
    (b : EntryCall k u n x ws other)
    (layout : EntryAccess.layout s = EntryAccess.layout u) :
    ∃ t v tr, Completed s t tr ∧ Completed u v tr ∧
      tr.length ≤ 6500 ∧ t.regs.rax = v.regs.rax := by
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
  exact ⟨t,v,tr,left,right,bound,code⟩

structure EndpointCall (g : Grants) (s : Cpu) (m : Arm64.Memory) (x : Input) (ws : List EntrySet.Entry)
    (sk : Vector UInt8 32) : Prop where
  entry : SetEndpoint.X86_64.Entry g s
  incoming : Incoming m x sk s
  writes : SetEndpoint.X86_64.requestedEntries s = ws

theorem EndpointCall.pair (a : EndpointCall g s m x ws sk)
    (b : EndpointCall k u n x ws other)
    (layout : EndpointAccess.layout s = EndpointAccess.layout u)
    (family : SetEndpoint.X86_64.family s = SetEndpoint.X86_64.family u)
    (port : SetEndpoint.X86_64.port s = SetEndpoint.X86_64.port u) :
    ∃ t v tr, SetEndpoint.X86_64.Completed g s t tr ∧ SetEndpoint.X86_64.Completed k u v tr ∧
      tr.length ≤ 13200 ∧ t.regs.rax = v.regs.rax := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EndpointAccess.Layout → α) := congrArg f layout
  have same : SetEndpoint.X86_64.SamePublic s u := by
    exact ⟨⟨project (·.ip),project (·.sp),project (·.root),project (·.endpoint),keys⟩,
      family,port,project (·.back)⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := endpoint_pair a.entry b.entry same
  exact ⟨t,v,tr,left,right,bound,code⟩

end Discv5.Init.X86_64
