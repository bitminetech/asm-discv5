import ImportedProofs.Secp256k1Sign.InitPayloadRISCV64

namespace Discv5.Init.RISCV64

open Discv5.RecordChange.RISCV64
open Discv5.Baseline (Address)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input)

variable {s u : Machine} {p q : Placement} {base : Address}
variable {x : Input} {ws : List EntrySet.Entry} {sk : Vector UInt8 32} {m : Arm64.Memory}

variable {other : Vector UInt8 32} {n : Arm64.Memory}

structure EntryCall (p : Placement) (base : Address) (s : Machine) (m : Arm64.Memory) (x : Input) (ws : List EntrySet.Entry)
    (sk : Vector UInt8 32) : Prop where
  entry : Entry p s base
  incoming : Incoming m x sk p s
  writes : [input p s] = ws

theorem EntryCall.pair (a : EntryCall p base s m x ws sk)
    (b : EntryCall q base u n x ws other)
    (layout : EntryAccess.layout s base = EntryAccess.layout u base) :
    ∃ t v tr, Completed base s t tr ∧ Completed base u v tr ∧
      tr.length ≤ 14504 ∧ t.regs.get? .x10 = v.regs.get? .x10 := by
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
  exact ⟨t,v,tr,left,right,bound,code⟩

structure EndpointCall (p : Placement) (base : Address) (s : Machine) (m : Arm64.Memory) (x : Input) (ws : List EntrySet.Entry)
    (sk : Vector UInt8 32) : Prop where
  entry : SetEndpoint.RISCV64.Entry p s base
  incoming : Incoming m x sk p s
  writes : SetEndpoint.RISCV64.requestedEntries p s = ws

theorem EndpointCall.pair (a : EndpointCall p base s m x ws sk)
    (b : EndpointCall q base u n x ws other)
    (layout : EndpointAccess.layout s base = EndpointAccess.layout u base)
    (family : SetEndpoint.RISCV64.family p s = SetEndpoint.RISCV64.family q u)
    (port : SetEndpoint.RISCV64.port p s = SetEndpoint.RISCV64.port q u)
    (placement : SetEndpoint.RISCV64.storePlacement p = SetEndpoint.RISCV64.storePlacement q) :
    ∃ t v tr, SetEndpoint.RISCV64.Completed p base s t tr ∧ SetEndpoint.RISCV64.Completed q base u v tr ∧
      tr.length ≤ 29089 ∧ t.regs.get? .x10 = v.regs.get? .x10 := by
  have keys := congrArg (List.map EntrySet.Entry.key) (a.incoming.table.trans b.incoming.table.symm)
  have project {α : Type} (f : EndpointAccess.Layout → α) := congrArg f layout
  have same : SetEndpoint.RISCV64.SamePublic p q s u := by
    exact ⟨project (·.back),project (·.sp),project (·.root),project (·.endpoint),
      family,port,keys,placement⟩
  obtain ⟨t,v,tr,left,right,bound,code⟩ := endpoint_pair a.entry b.entry same
  exact ⟨t,v,tr,left,right,bound,code⟩

end Discv5.Init.RISCV64
