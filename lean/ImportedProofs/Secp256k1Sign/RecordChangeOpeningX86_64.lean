import ImportedProofs.Secp256k1Sign.RecordChangeGateX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnedX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

open Crypto.HMACSHA256.X86_64 (savedBase)

structure Opening (g : Grants) (s : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop where
  save : SaveGrant g s
  input : EventData s.mem.read (s.mem.readSize .q) s.regs.rsi req
  data : StateInput (byteView s.mem) (rootPtr s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  event : covers live s.regs.rsi req.extent
  stack : ∀ q, live q → 48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat
  journalApart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j
  fits : (rootPtr s).toNat + 2096 ≤ 2^64

variable {s t u v : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry} {g k : Grants}

theorem Opening.start {tr} (a : Opening g s x req sk live) (save : Saved s t tr) :
    AfterSave s t x req sk ∧ Retained live s.mem.read t.mem.read := by
  refine ⟨save.begin a.save a.input (fun i hi => a.stack _ (a.event i hi))
    (fun i hi => a.journalApart _ (a.event i hi)) a.data a.order,?_⟩
  exact save.resident a.save a.stack a.journalApart

structure EntryLoan (g : Grants) (s : Cpu) (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop extends Opening g s x (.entry e) sk live where
  fall : canonical (s.rip + 72) = true
  target : canonical (s.rip - BitVec.ofNat 64 (distance .entry)) = true
  apart : ∀ i < 48 + e.value.length, 8 ≤ (s.regs.rsi + BitVec.ofNat 64 i - ((s.regs.rsp - 56) - 8)).toNat
  off : ∀ i < 2096, 8 ≤ ((rootPtr s) + BitVec.ofNat 64 i - ((s.regs.rsp - 56) - 8)).toNat
  images : EntryAccess.Grant g s.mem (entrySite s e)
  code0 : covers live (entrySite s e).callerCode.base (entrySite s e).callerCode.size
  code1 : covers live (entrySite s e).copyCode.base (entrySite s e).copyCode.size
  separate : ∀ i < 2096, ¬(entrySite s e).stack.Contains (rootPtr s + BitVec.ofNat 64 i)

theorem EntryLoan.ready {tr} (a : EntryLoan g s x e sk live) (save : Saved s t tr) :
    AfterSave s t x (.entry e) sk ∧
    EntryAccess.layout (toEntry t) = entrySite s e ∧
    EntryRun g (toEntry t) (byteView s.mem) x (.entry e) sk
      (window t.mem.read t.regs.r12) := by
  obtain ⟨h,resident⟩ := a.start save
  have push : ∀ q, live q → 8 ≤ (q - ((s.regs.rsp - 56) - 8)).toNat := by
    intro q hq
    rw [BitVec.sub_sub]
    exact (a.stack q hq).2
  exact ⟨h,h.entry_from_caller a.fall a.target a.apart a.off resident push a.images a.code0 a.code1 a.fits a.separate⟩

structure EndpointLoan (g : Grants) (s : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live : Address → Prop) : Prop extends Opening g s x req sk live where
  endpoint : req.endpoint = true
  fall : canonical (s.rip + 72) = true
  target : canonical (s.rip - BitVec.ofNat 64 (distance .endpoint)) = true
  apart : ∀ i < 48, 8 ≤ (s.regs.rsi + BitVec.ofNat 64 i - ((s.regs.rsp - 56) - 8)).toNat
  off : ∀ i < 2096, 8 ≤ ((rootPtr s) + BitVec.ofNat 64 i - ((s.regs.rsp - 56) - 8)).toNat
  images : EndpointAccess.Grant g s.mem (endpointSite s)
  code0 : covers live (endpointSite s).callerCode.base (endpointSite s).callerCode.size
  code1 : covers live (endpointSite s).entryCode.base (endpointSite s).entryCode.size
  code2 : covers live (endpointSite s).copyCode.base (endpointSite s).copyCode.size
  code3 : covers live (endpointSite s).storeCode.base (endpointSite s).storeCode.size
  constants : ∀ d ∈ SetEndpoint.X86_64.literalBindings, covers live (SetEndpoint.X86_64.literalRegion (endpointSite s).ip d).base d.2.length
  separate : ∀ i < 2096, ¬(endpointSite s).stack.Contains (rootPtr s + BitVec.ofNat 64 i)

theorem EndpointLoan.ready {tr} (a : EndpointLoan g s x req sk live) (save : Saved s t tr) :
    AfterSave s t x req sk ∧
    EndpointAccess.layout (toEndpoint t) = endpointSite s ∧
    (SetEndpoint.X86_64.family (toEndpoint t),SetEndpoint.X86_64.port (toEndpoint t)) = req.header ∧
    EndpointRun g (toEndpoint t) (byteView s.mem) x req sk
      (window t.mem.read t.regs.r12) := by
  obtain ⟨h,resident⟩ := a.start save
  have push : ∀ q, live q → 8 ≤ (q - ((s.regs.rsp - 56) - 8)).toNat := by
    intro q hq
    rw [BitVec.sub_sub]
    exact (a.stack q hq).2
  exact ⟨h,h.endpoint_from_caller a.endpoint a.fall a.target a.apart a.off resident push a.images a.code0 a.code1 a.code2 a.code3 a.constants a.fits a.separate⟩

end Discv5.RecordChange.X86_64
