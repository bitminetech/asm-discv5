import ImportedProofs.Secp256k1Sign.RecordChangeBeginX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeControl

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

theorem AfterSave.entry (h : AfterSave initial s x (.entry e) sk)
    (fall : canonical (initial.rip + 72) = true)
    (target : canonical (initial.rip - BitVec.ofNat 64 (distance .entry)) = true)
    (apart : ∀ i < 48 + e.value.length, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (off : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (grant : EntryAccess.Grant g (s.mem.writeSize .q (s.regs.rsp - 8) (initial.rip + 96))
      ⟨initial.rip - BitVec.ofNat 64 (distance .entry),s.regs.rsp - 8,s.regs.rbp,initial.rip + 96,
        s.regs.rbx + 24,e.key.length,
        s.regs.rbx + 48,e.value.length⟩)
    (fits : s.regs.rbp.toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(EntrySet.X86_64.stack (toEntry s)).Contains (stateAddress (toEntry s) + BitVec.ofNat 64 i)) :
    EntryRun g (toEntry s) (byteView initial.mem) x (.entry e) sk
      (window s.mem.read s.regs.r12) := by
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | endpoint _ impossible => cases impossible
  | entry tag _ fields =>
    obtain ⟨incoming,entry,writes⟩ := prepare_entry h.pc h.regs.1 tag fall target apart valid.1 fields h.regs.2.1 off
      h.data h.order h.stable grant
    obtain ⟨ip,back,root,ptr,_,valuePtr,_, sp,active,mem⟩ := enter_entry s initial.rip h.pc h.regs.1 (by rw [kind,tag];decide) fall target
    refine ⟨entry,?_,separate,incoming,valid,?_,by rw [writes];rfl⟩
    · rw [stateAddress,root];exact fits
    · rw [stateAddress,root];exact h.backup

theorem AfterSave.endpoint (h : AfterSave initial s x req sk)
    (endpoint : req.endpoint = true)
    (fall : canonical (initial.rip + 72) = true)
    (target : canonical (initial.rip - BitVec.ofNat 64 (distance .endpoint)) = true)
    (apart : ∀ i < 48, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (off : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (grant : EndpointAccess.Grant g (s.mem.writeSize .q (s.regs.rsp - 8) (initial.rip + 70))
      ⟨initial.rip - BitVec.ofNat 64 (distance .endpoint),s.regs.rsp - 8,s.regs.rbp,initial.rip + 70,
        s.regs.rbx + 16⟩)
    (fits : s.regs.rbp.toNat + 2096 ≤ 2^64)
    (separate : ∀ i < 2096, ¬(SetEndpoint.X86_64.stack (toEndpoint s)).Contains (stateAddress (toEndpoint s) + BitVec.ofNat 64 i)) :
    EndpointRun g (toEndpoint s) (byteView initial.mem) x req sk
      (window s.mem.read s.regs.r12) := by
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | entry => contradiction
  | endpoint tag fields =>
    obtain ⟨incoming,entry,writes⟩ := prepare_endpoint h.pc h.regs.1 tag fall target apart fields h.regs.2.1 off
      h.data h.order h.stable grant
    obtain ⟨ip,back,root,ptr,sp,active,mem⟩ := enter_endpoint s initial.rip h.pc h.regs.1 tag fall target
    refine ⟨entry,?_,separate,incoming,valid,?_,writes⟩
    · rw [stateAddress,root];exact fits
    · rw [stateAddress,root];exact h.backup

end Discv5.RecordChange.X86_64
