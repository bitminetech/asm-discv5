import ImportedProofs.Secp256k1Sign.RecordChangeGateARM64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnedARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint


structure Opening (s : State) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop where
  save : SaveGrant s
  input : EventData s.mem.read8 s.mem.read64 (s.readReg64 .x1) req
  data : StateInput s.mem (rootPtr s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  event : covers live (s.readReg64 .x1) req.extent
  code : ∀ q, (s.mem.perm q).x = true → live q
  stack : ∀ q, live q → 96 ≤ (q - (s.sp - 96)).toNat
  journalApart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j
  fits : (rootPtr s).toNat + 2096 ≤ 2^64

variable {s t u v : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry}

theorem Opening.start {tr} (a : Opening s x req sk live) (save : Saved s t tr) :
    AfterSave s t x req sk ∧ Resident live s.mem t.mem := by
  refine ⟨save.begin a.save a.input (fun i hi => a.stack _ (a.event i hi))
    (fun i hi => a.journalApart _ (a.event i hi)) a.data a.order,?_⟩
  exact save.resident a.save a.code a.stack a.journalApart

structure EntryLoan (s : State) (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop extends Opening s x (.entry e) sk live where
  read : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true
  key : s.mem.canRead (s.readReg64 .x1 + 16) 8 = true
  value : s.mem.canRead (s.readReg64 .x1 + 40) 8 = true
  images : EntryAccess.Grant s.mem (entrySite s e)
  separate : ∀ i < 2096, ¬(entrySite s e).stack.Contains (rootPtr s + BitVec.ofNat 64 i)

theorem EntryLoan.ready {tr} (a : EntryLoan s x e sk live) (save : Saved s t tr) :
    AfterSave s t x (.entry e) sk ∧
    EntryAccess.layout (toEntry t) = entrySite s e ∧
    EntryRun (toEntry t) s.mem x (.entry e) sk
      (window t.mem.read8 (t.readReg64 .x21)) := by
  obtain ⟨h,resident⟩ := a.start save
  exact ⟨h,h.entry_from_caller a.read a.key a.value resident a.images a.fits a.separate⟩

structure EndpointLoan (s : State) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop extends Opening s x req sk live where
  endpoint : req.endpoint = true
  read : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true
  images : EndpointAccess.Grant s.mem (endpointSite s)
  constants : ∀ d ∈ SetEndpoint.ARM64.literalBindings, covers live (SetEndpoint.ARM64.literalRegion (endpointSite s).ip d).base d.2.length
  separate : ∀ i < 2096, ¬(endpointSite s).stack.Contains (rootPtr s + BitVec.ofNat 64 i)

theorem EndpointLoan.ready {tr} (a : EndpointLoan s x req sk live) (save : Saved s t tr) :
    AfterSave s t x req sk ∧
    EndpointAccess.layout (toEndpoint t) = endpointSite s ∧
    (SetEndpoint.ARM64.family (toEndpoint t),SetEndpoint.ARM64.port (toEndpoint t)) = req.header ∧
    EndpointRun (toEndpoint t) s.mem x req sk
      (window t.mem.read8 (t.readReg64 .x21)) := by
  obtain ⟨h,resident⟩ := a.start save
  exact ⟨h,h.endpoint_from_caller a.endpoint a.read resident a.images a.constants a.fits a.separate⟩

end Discv5.RecordChange.ARM64
