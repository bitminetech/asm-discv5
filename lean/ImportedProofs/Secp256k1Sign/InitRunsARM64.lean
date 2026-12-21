import ImportedProofs.Secp256k1Sign.InitPayloadARM64

namespace Discv5.Init.ARM64

open Discv5.RecordChange.ARM64
open Discv5.Baseline (Address)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input)

variable {s u : State}
variable {x : Input} {ws : List EntrySet.Entry} {sk : Vector UInt8 32} {m : Arm64.Memory}

variable {other : Vector UInt8 32} {n : Arm64.Memory}

structure EntryCall (s : State) (m : Arm64.Memory) (x : Input) (ws : List EntrySet.Entry)
    (sk : Vector UInt8 32) : Prop where
  entry : Entry s
  incoming : Incoming m x sk s
  writes : [input s] = ws

theorem EntryCall.pair (a : EntryCall s m x ws sk)
    (b : EntryCall u n x ws other)
    (layout : EntryAccess.layout s = EntryAccess.layout u) :
    ∃ t v tr, Completed s t tr ∧ Completed u v tr ∧
      tr.length ≤ 6500 ∧ t.readReg64 .x0 = v.readReg64 .x0 := by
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

structure EndpointCall (s : State) (m : Arm64.Memory) (x : Input) (ws : List EntrySet.Entry)
    (sk : Vector UInt8 32) : Prop where
  entry : SetEndpoint.ARM64.Entry s
  incoming : Incoming m x sk s
  writes : SetEndpoint.ARM64.requestedEntries s = ws

theorem EndpointCall.pair (a : EndpointCall s m x ws sk)
    (b : EndpointCall u n x ws other)
    (layout : EndpointAccess.layout s = EndpointAccess.layout u)
    (family : SetEndpoint.ARM64.family s = SetEndpoint.ARM64.family u)
    (port : SetEndpoint.ARM64.port s = SetEndpoint.ARM64.port u) :
    ∃ t v tr, SetEndpoint.ARM64.Completed s t tr ∧ SetEndpoint.ARM64.Completed u v tr ∧
      tr.length ≤ 13200 ∧ t.readReg64 .x0 = v.readReg64 .x0 := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EndpointAccess.Layout → α) := congrArg f layout
  have same : SetEndpoint.ARM64.SamePublic s u := by
    exact ⟨⟨project (·.ip),project (·.sp),project (·.root),project (·.endpoint),keys⟩,
      family,port,project (·.back)⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := endpoint_pair a.entry b.entry same
  exact ⟨t,v,tr,left,right,bound,code⟩

end Discv5.Init.ARM64
