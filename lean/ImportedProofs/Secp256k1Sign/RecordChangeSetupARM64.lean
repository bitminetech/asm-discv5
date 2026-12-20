import ImportedProofs.Secp256k1Sign.RecordChangeBeginARM64
import ImportedProofs.Secp256k1Sign.RecordChangeControl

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

theorem AfterSave.entry (h : AfterSave initial s x (.entry e) sk)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true)
    (grant : EntryAccess.Grant s.mem
      ⟨initial.pc - BitVec.ofNat 64 (distance .entry),s.sp,(s.readReg64 .x20),initial.pc + 116,
        s.readReg64 .x19 + 24,e.key.length,
        s.readReg64 .x19 + 48,e.value.length⟩)
    (fits : (s.readReg64 .x20).toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(EntrySet.ARM64.stack (toEntry s)).Contains (stateAddress (toEntry s) + BitVec.ofNat 64 i)) :
    EntryRun (toEntry s) initial.mem x (.entry e) sk
      (window s.mem.read8 (s.readReg64 .x21)) := by
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | endpoint _ impossible => cases impossible
  | entry tag _ fields =>
    obtain ⟨incoming,entry,writes⟩ := prepare_entry h.pc tag read key value fields h.regs.1 valid.1
      h.data h.order h.stable grant
    obtain ⟨ip,back,root,ptr,_,valuePtr,_, sp,active,mem⟩ := enter_entry s initial.pc h.pc (by rw [kind,tag];decide) read key value
    refine ⟨entry,?_,separate,incoming,valid,?_,by rw [writes];rfl⟩
    · rw [stateAddress,root];exact fits
    · rw [stateAddress,root];exact h.backup

theorem AfterSave.endpoint (h : AfterSave initial s x req sk)
    (endpoint : req.endpoint = true)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (grant : EndpointAccess.Grant s.mem
      ⟨initial.pc - BitVec.ofNat 64 (distance .endpoint),s.sp,(s.readReg64 .x20),initial.pc + 88,
        s.readReg64 .x19 + 16⟩)
    (fits : (s.readReg64 .x20).toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(SetEndpoint.ARM64.stack (toEndpoint s)).Contains (stateAddress (toEndpoint s) + BitVec.ofNat 64 i)) :
    EndpointRun (toEndpoint s) initial.mem x req sk
      (window s.mem.read8 (s.readReg64 .x21)) := by
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | entry => contradiction
  | endpoint tag fields =>
    obtain ⟨incoming,entry,writes⟩ := prepare_endpoint h.pc tag read fields h.regs.1
      h.data h.order h.stable grant
    obtain ⟨ip,back,root,ptr,sp,active,mem⟩ := enter_endpoint s initial.pc h.pc tag read
    refine ⟨entry,?_,separate,incoming,valid,?_,writes⟩
    · rw [stateAddress,root];exact fits
    · rw [stateAddress,root];exact h.backup

end Discv5.RecordChange.ARM64
