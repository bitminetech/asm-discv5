import ImportedProofs.Secp256k1Sign.RecordChangeSetupX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeAcrossX86_64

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

variable {s : Cpu} {e : EntrySet.Entry} {req : Request}
variable {x : Input} {sk : Vector UInt8 32} {g : Grants}

variable {initial : Cpu}

open Crypto.HMACSHA256.X86_64 (store64_outside)
variable {live : Address → Prop}

def entrySite (initial : Cpu) (e : EntrySet.Entry) : EntryAccess.Layout :=
  ⟨initial.rip - BitVec.ofNat 64 (distance .entry),(initial.regs.rsp - 56) - 8,(rootPtr initial),initial.rip + 96,
        initial.regs.rsi + 24,e.key.length,
        initial.regs.rsi + 48,e.value.length⟩

theorem AfterSave.entry_from_caller (h : AfterSave initial s x (.entry e) sk)
    (fall : canonical (initial.rip + 72) = true)
    (target : canonical (initial.rip - BitVec.ofNat 64 (distance .entry)) = true)
    (apart : ∀ i < 48 + e.value.length, 8 ≤ (initial.regs.rsi + BitVec.ofNat 64 i - ((initial.regs.rsp - 56) - 8)).toNat)
    (off : ∀ i < 2096, 8 ≤ ((rootPtr initial) + BitVec.ofNat 64 i - ((initial.regs.rsp - 56) - 8)).toNat)
    (resident : Retained live initial.mem.read s.mem.read)
    (push : ∀ q, live q → 8 ≤ (q - ((initial.regs.rsp - 56) - 8)).toNat)
    (images : EntryAccess.Grant g initial.mem (entrySite initial e))
    (code0 : covers live (entrySite initial e).callerCode.base (entrySite initial e).callerCode.size)
    (code1 : covers live (entrySite initial e).copyCode.base (entrySite initial e).copyCode.size)
    (fits : (rootPtr initial).toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(entrySite initial e).stack.Contains (rootPtr initial + BitVec.ofNat 64 i)) :
    EntryAccess.layout (toEntry s) = entrySite initial e ∧
    EntryRun g (toEntry s) (byteView initial.mem) x (.entry e) sk
      (window s.mem.read s.regs.r12) := by
  have kept : Retained live initial.mem.read (s.mem.writeSize .q (s.regs.rsp - 8) (initial.rip + 96)).read := by
    apply resident.trans
    intro q hq
    exact store64_outside _ _ _ _ (by rw [h.stack];exact push q hq)
  have grant := images.rebase kept code0 code1
  unfold entrySite at grant
  rw [← h.stack,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1] at grant
  rw [← h.stack,← h.regs.2.2.2.1] at apart
  rw [← h.stack,← h.regs.2.2.2.2.1] at off
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | endpoint _ impossible => cases impossible
  | entry tag _ fields =>
    obtain ⟨_,len,val⟩ := entry_event h.pc h.regs.1 tag fall target apart valid.1 fields
    obtain ⟨ip,back,root,ptr,_,valuePtr,_, sp,active,mem⟩ := enter_entry s initial.rip h.pc h.regs.1 (by rw [kind,tag];decide) fall target
    constructor
    · rw [entrySite,← h.stack,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1]
      rw [sp] at back
      simp only [EntryAccess.layout,stateAddress,continuation,
        keyLoan,valueLoan,len,val,valuePtr,ip,back,root,ptr,sp]
    · apply AfterSave.entry h fall target apart off grant
      · rw [h.regs.2.2.2.2.1];exact fits
      · rw [EntrySet.X86_64.stack,stateAddress,sp,root,h.stack,h.regs.2.2.2.2.1]
        exact separate

def endpointSite (initial : Cpu) : EndpointAccess.Layout :=
  ⟨initial.rip - BitVec.ofNat 64 (distance .endpoint),(initial.regs.rsp - 56) - 8,(rootPtr initial),initial.rip + 70,
        initial.regs.rsi + 16⟩

theorem AfterSave.endpoint_from_caller (h : AfterSave initial s x req sk)
    (endpoint : req.endpoint = true)
    (fall : canonical (initial.rip + 72) = true)
    (target : canonical (initial.rip - BitVec.ofNat 64 (distance .endpoint)) = true)
    (apart : ∀ i < 48, 8 ≤ (initial.regs.rsi + BitVec.ofNat 64 i - ((initial.regs.rsp - 56) - 8)).toNat)
    (off : ∀ i < 2096, 8 ≤ ((rootPtr initial) + BitVec.ofNat 64 i - ((initial.regs.rsp - 56) - 8)).toNat)
    (resident : Retained live initial.mem.read s.mem.read)
    (push : ∀ q, live q → 8 ≤ (q - ((initial.regs.rsp - 56) - 8)).toNat)
    (images : EndpointAccess.Grant g initial.mem (endpointSite initial))
    (code0 : covers live (endpointSite initial).callerCode.base (endpointSite initial).callerCode.size)
    (code1 : covers live (endpointSite initial).entryCode.base (endpointSite initial).entryCode.size)
    (code2 : covers live (endpointSite initial).copyCode.base (endpointSite initial).copyCode.size)
    (code3 : covers live (endpointSite initial).storeCode.base (endpointSite initial).storeCode.size)
    (constants : ∀ d ∈ SetEndpoint.X86_64.literalBindings, covers live (SetEndpoint.X86_64.literalRegion (endpointSite initial).ip d).base d.2.length)
    (fits : (rootPtr initial).toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(endpointSite initial).stack.Contains (rootPtr initial + BitVec.ofNat 64 i)) :
    EndpointAccess.layout (toEndpoint s) = endpointSite initial ∧
    (SetEndpoint.X86_64.family (toEndpoint s),SetEndpoint.X86_64.port (toEndpoint s)) = req.header ∧
    EndpointRun g (toEndpoint s) (byteView initial.mem) x req sk
      (window s.mem.read s.regs.r12) := by
  have kept : Retained live initial.mem.read (s.mem.writeSize .q (s.regs.rsp - 8) (initial.rip + 70)).read := by
    apply resident.trans
    intro q hq
    exact store64_outside _ _ _ _ (by rw [h.stack];exact push q hq)
  have grant := images.rebase kept code0 code1 code2 code3 constants
  unfold endpointSite at grant
  rw [← h.stack,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1] at grant
  rw [← h.stack,← h.regs.2.2.2.1] at apart
  rw [← h.stack,← h.regs.2.2.2.2.1] at off
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | entry => contradiction
  | endpoint tag fields =>
    have header := (endpoint_event h.pc h.regs.1 tag fall target apart fields).2
    obtain ⟨ip,back,root,ptr,sp,active,mem⟩ := enter_endpoint s initial.rip h.pc h.regs.1 tag fall target
    constructor
    · rw [endpointSite,← h.stack,← h.regs.2.2.2.1,← h.regs.2.2.2.2.1]
      rw [sp] at back
      simp only [EndpointAccess.layout,SetEndpoint.X86_64.endpointRegion,SetEndpoint.X86_64.stateAddress,SetEndpoint.X86_64.continuation,
        ip,back,root,ptr,sp]
    · refine ⟨header,?_⟩
      apply AfterSave.endpoint h endpoint fall target apart off grant
      · rw [h.regs.2.2.2.2.1];exact fits
      · rw [SetEndpoint.X86_64.stack,stateAddress,sp,root,h.stack,h.regs.2.2.2.2.1]
        exact separate

end Discv5.RecordChange.X86_64
