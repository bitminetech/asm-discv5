import ImportedProofs.Secp256k1Sign.RecordChangeGateRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnedRISCV64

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


structure Opening (layout : TranslatedMemory) (p : Placement) (c : Copy.RISCV64.Placement)
    (s : CPU) (m : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop where
  save : SaveGrant layout c s m
  physical : p.physical = c.physical
  input : EventData s.mem.read8 s.mem.read64 (s.reg 11) req
  data : StateInput s.mem (rootPtr s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  event : covers live (s.reg 11) req.extent
  stack : ∀ i < req.extent, Outside s (s.reg 11 + BitVec.ofNat 64 i)
  visible : ∀ i < req.extent, layout.observed (s.reg 11 + BitVec.ofNat 64 i)
  journal : ∀ i < 1544, layout.observed (tmpPtr s + BitVec.ofNat 64 i)
  apart : ∀ q, live q → ∀ j < 1544, c.physical q ≠ c.physical (tmpPtr s + BitVec.ofNat 64 j)

variable {layout : TranslatedMemory} {p : Placement} {c : Copy.RISCV64.Placement}
    {s t : CPU} {m n k : RegisterMachine} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {live : Address → Prop} {e : EntrySet.Entry}

theorem Opening.start {tr} (a : Opening layout p c s m x req sk live)
    (save : Saved c s m n tr) (mapped : VirtualState layout n t) :
    AfterSave s t x req sk ∧ Retained live (view p m).byteAt (view p n).byteAt := by
  refine ⟨save.begin a.save mapped a.input a.stack a.visible (fun i hi => a.apart _ (a.event i hi))
    a.journal a.data a.order,?_⟩
  exact save.resident a.save a.physical a.apart

structure EntryLoan (layout : TranslatedMemory) (p : Placement) (c : Copy.RISCV64.Placement)
    (s : CPU) (m : RegisterMachine) (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop extends Opening layout p c s m x (.entry e) sk live where
  images : EntryAccess.Grant p m (entrySite s e)
  code0 : covers live (entrySite s e).ip (Discv5.EntrySet.RISCV64.image).length
  code1 : covers live (EntrySet.RISCV64.copyPC (entrySite s e).ip) (Discv5.Copy.Image.riscv64).length

theorem EntryLoan.ready {tr} (a : EntryLoan layout p c s m x e sk live)
    (save : Saved c s m n tr) (mapped : VirtualState layout n t)
    (frame : Retained live (view p n).byteAt (view p k).byteAt)
    (mapping : VirtualState layout k (toEntry s.pc t))
    (platform : Boundary p k (s.pc + relative .entry))
    (separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p k (p.physical (stateAddress k + BitVec.ofNat 64 i))) :
    AfterSave s t x (.entry e) sk ∧
    EntryAccess.layout k (s.pc + relative .entry) = entrySite s e ∧
    EntryRun p (s.pc + relative .entry) k s.mem x (.entry e) sk
      (window t.mem.read8 (t.reg 19)) := by
  obtain ⟨h,resident⟩ := a.start save mapped
  have phys : ∀ q, p.physical q = layout.backing q := by rw [a.physical];exact a.save.physical
  exact ⟨h,h.entry_from_caller mapping phys a.visible a.save.visible
    (resident.trans frame) a.images a.code0 a.code1 platform separate⟩

structure EndpointLoan (layout : TranslatedMemory) (p : Placement) (c : Copy.RISCV64.Placement)
    (s : CPU) (m : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop extends Opening layout p c s m x req sk live where
  endpoint : req.endpoint = true
  images : EndpointAccess.Grant p m (endpointSite s)
  code0 : covers live (endpointSite s).ip (Discv5.SetEndpoint.RISCV64.image).length
  code1 : covers live (SetEndpoint.RISCV64.entrySetPC (endpointSite s).ip) (Discv5.EntrySet.Image.riscv64).length
  code2 : covers live (Discv5.EntrySet.RISCV64.copyPC (SetEndpoint.RISCV64.entrySetPC (endpointSite s).ip)) (Discv5.Copy.Image.riscv64).length
  code3 : covers live (SetEndpoint.RISCV64.storeBEPC (endpointSite s).ip) ((Discv5.StoreBE.RISCV64.imageBytes.map UInt8.ofBitVec)).length
  constants : ∀ d ∈ SetEndpoint.RISCV64.literalBindings, covers live (SetEndpoint.RISCV64.literalRegion (endpointSite s).ip d).base d.2.length

theorem EndpointLoan.ready {tr} (a : EndpointLoan layout p c s m x req sk live)
    (save : Saved c s m n tr) (mapped : VirtualState layout n t)
    (frame : Retained live (view p n).byteAt (view p k).byteAt)
    (mapping : VirtualState layout k (toEndpoint s.pc t))
    (platform : SetEndpoint.RISCV64.Boundary p k (s.pc + relative .endpoint))
    (separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p k (p.physical (stateAddress k + BitVec.ofNat 64 i))) :
    AfterSave s t x req sk ∧
    EndpointAccess.layout k (s.pc + relative .endpoint) = endpointSite s ∧
    (SetEndpoint.RISCV64.family p k,SetEndpoint.RISCV64.port p k) = req.header ∧
    EndpointRun p (s.pc + relative .endpoint) k s.mem x req sk
      (window t.mem.read8 (t.reg 19)) := by
  obtain ⟨h,resident⟩ := a.start save mapped
  have phys : ∀ q, p.physical q = layout.backing q := by rw [a.physical];exact a.save.physical
  have visible : ∀ i < 48, layout.observed (s.reg 11 + BitVec.ofNat 64 i) := by
    have total : req.extent = 48 := by
      have ep := a.endpoint
      cases req <;> first | rfl | contradiction
    rw [← total];exact a.visible
  exact ⟨h,h.endpoint_from_caller a.endpoint mapping phys visible a.save.visible
    (resident.trans frame) a.images a.code0 a.code1 a.code2 a.code3 a.constants platform separate⟩

end Discv5.RecordChange.RISCV64
