import ImportedProofs.Secp256k1Sign.RecordChangeSetupARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAcrossARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

variable {s : State} {e : EntrySet.Entry} {req : Request}
variable {x : Input} {sk : Vector UInt8 32}

variable {initial : State}

variable {live : Address → Prop}

def entrySite (initial : State) (e : EntrySet.Entry) : EntryAccess.Layout :=
  ⟨initial.pc - BitVec.ofNat 64 (distance .entry),initial.sp - 96,(rootPtr initial),initial.pc + 116,
        initial.readReg64 .x1 + 24,e.key.length,
        initial.readReg64 .x1 + 48,e.value.length⟩

theorem AfterSave.entry_from_caller (h : AfterSave initial s x (.entry e) sk)
    (read : initial.mem.canRead (initial.readReg64 .x1 + 8) 8 = true)
    (key : initial.mem.canRead (initial.readReg64 .x1 + 16) 8 = true)
    (value : initial.mem.canRead (initial.readReg64 .x1 + 40) 8 = true)
    (resident : Resident live initial.mem s.mem)
    (images : EntryAccess.Grant initial.mem (entrySite initial e))
    (fits : (rootPtr initial).toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(entrySite initial e).stack.Contains (rootPtr initial + BitVec.ofNat 64 i)) :
    EntryAccess.layout (toEntry s) = entrySite initial e ∧
    EntryRun (toEntry s) initial.mem x (.entry e) sk
      (window s.mem.read8 (s.readReg64 .x21)) := by
  have grant := images.rebase resident
  unfold entrySite at grant
  rw [← h.regs.2.1,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1] at grant
  have read := resident.canRead read
  rw [← h.regs.2.2.2.1] at read
  have key := resident.canRead key
  rw [← h.regs.2.2.2.1] at key
  have value := resident.canRead value
  rw [← h.regs.2.2.2.1] at value
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | endpoint _ impossible => cases impossible
  | entry tag _ fields =>
    obtain ⟨_,len,val⟩ := entry_event h.pc tag read key value fields
    obtain ⟨ip,back,root,ptr,_,valuePtr,_, sp,active,mem⟩ := enter_entry s initial.pc h.pc (by rw [kind,tag];decide) read key value
    constructor
    · rw [entrySite,← h.regs.2.1,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1]
      simp only [EntryAccess.layout,stateAddress,continuation,
        keyLoan,valueLoan,len,val,valuePtr,ip,back,root,ptr,sp]
    · apply AfterSave.entry h read key value grant
      · rw [h.regs.2.2.2.2.1];exact fits
      · rw [EntrySet.ARM64.stack,stateAddress,sp,root,h.regs.2.1,h.regs.2.2.2.2.1]
        exact separate

def endpointSite (initial : State) : EndpointAccess.Layout :=
  ⟨initial.pc - BitVec.ofNat 64 (distance .endpoint),initial.sp - 96,(rootPtr initial),initial.pc + 88,
        initial.readReg64 .x1 + 16⟩

theorem AfterSave.endpoint_from_caller (h : AfterSave initial s x req sk)
    (endpoint : req.endpoint = true)
    (read : initial.mem.canRead (initial.readReg64 .x1 + 8) 8 = true)
    (resident : Resident live initial.mem s.mem)
    (images : EndpointAccess.Grant initial.mem (endpointSite initial))
    (constants : ∀ d ∈ SetEndpoint.ARM64.literalBindings, covers live (SetEndpoint.ARM64.literalRegion (endpointSite initial).ip d).base d.2.length)
    (fits : (rootPtr initial).toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(endpointSite initial).stack.Contains (rootPtr initial + BitVec.ofNat 64 i)) :
    EndpointAccess.layout (toEndpoint s) = endpointSite initial ∧
    (SetEndpoint.ARM64.family (toEndpoint s),SetEndpoint.ARM64.port (toEndpoint s)) = req.header ∧
    EndpointRun (toEndpoint s) initial.mem x req sk
      (window s.mem.read8 (s.readReg64 .x21)) := by
  have grant := images.rebase resident constants
  unfold endpointSite at grant
  rw [← h.regs.2.1,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1] at grant
  have read := resident.canRead read
  rw [← h.regs.2.2.2.1] at read
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | entry => contradiction
  | endpoint tag fields =>
    have header := (endpoint_event h.pc tag read fields).2
    obtain ⟨ip,back,root,ptr,sp,active,mem⟩ := enter_endpoint s initial.pc h.pc tag read
    constructor
    · rw [endpointSite,← h.regs.2.1,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1]
      simp only [EndpointAccess.layout,SetEndpoint.ARM64.endpointRegion,stateAddress,SetEndpoint.ARM64.continuation,
        ip,back,root,ptr,sp]
    · refine ⟨header,?_⟩
      apply AfterSave.endpoint h endpoint read grant
      · rw [h.regs.2.2.2.2.1];exact fits
      · rw [SetEndpoint.ARM64.stack,stateAddress,sp,root,h.regs.2.1,h.regs.2.2.2.2.1]
        exact separate

end Discv5.RecordChange.ARM64
