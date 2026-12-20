import ImportedProofs.Secp256k1Sign.RecordChangeBeginRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeControl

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

variable {s : CPU} {e : EntrySet.Entry} {req : Request}
    {layout : TranslatedMemory} {m : RegisterMachine} {p : Placement}
    {x : Input} {sk : Vector UInt8 32}

variable {initial : CPU}

theorem AfterSave.entry (h : AfterSave initial s x (.entry e) sk)
    (mapping : VirtualState layout m (toEntry initial.pc s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48 + e.value.length, layout.observed (s.reg 9 + BitVec.ofNat 64 i))
    (observed : ∀ i < 2096, layout.observed (s.reg 18 + BitVec.ofNat 64 i))
    (grant : EntryAccess.Grant p m
      ⟨initial.pc + relative .entry,s.reg 2,s.reg 18,initial.pc + 100,
        s.reg 9 + 24,e.key.length,s.reg 9 + 48,e.value.length⟩)
    (platform : Boundary p m (initial.pc + relative .entry))
    (separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p m (p.physical (stateAddress m + BitVec.ofNat 64 i))) :
    EntryRun p (initial.pc + relative .entry) m initial.mem x (.entry e) sk
      (window s.mem.read8 (s.reg 19)) := by
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | endpoint _ impossible => cases impossible
  | entry tag _ fields =>
    obtain ⟨incoming,entry,writes⟩ := prepare_entry h.pc tag mapping physical visible valid.1 fields
      h.data h.order observed h.stable grant platform
    obtain ⟨ip,back,root,ptr,keySize,valuePtr,valueSize,sp,mem⟩ := enter_entry s initial.pc h.pc (by rw [kind,tag];decide)
    have reg : m.regs.get? .x10 = some (s.reg 18) := by
      have eq := mapping.regs.gprs 10
      rw [root] at eq
      change (m.regs.get? .x10).map id = some (s.reg 18) at eq
      rwa [Option.map_id] at eq
    refine ⟨entry,separate,incoming,valid,?_,by rw [writes];rfl⟩
    rw [stateAddress,reg];exact h.backup

theorem AfterSave.endpoint (h : AfterSave initial s x req sk)
    (endpoint : req.endpoint = true)
    (mapping : VirtualState layout m (toEndpoint initial.pc s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48, layout.observed (s.reg 9 + BitVec.ofNat 64 i))
    (observed : ∀ i < 2096, layout.observed (s.reg 18 + BitVec.ofNat 64 i))
    (grant : EndpointAccess.Grant p m
      ⟨initial.pc + relative .endpoint,s.reg 2,s.reg 18,initial.pc + 80,
        s.reg 9 + 16⟩)
    (platform : SetEndpoint.RISCV64.Boundary p m (initial.pc + relative .endpoint))
    (separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p m (p.physical (stateAddress m + BitVec.ofNat 64 i))) :
    EndpointRun p (initial.pc + relative .endpoint) m initial.mem x req sk
      (window s.mem.read8 (s.reg 19)) := by
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | entry => contradiction
  | endpoint tag fields =>
    obtain ⟨incoming,entry,writes⟩ := prepare_endpoint h.pc tag mapping physical visible fields
      h.data h.order observed h.stable grant platform
    obtain ⟨ip,back,root,ptr,sp,mem⟩ := enter_endpoint s initial.pc h.pc tag
    have reg : m.regs.get? .x10 = some (s.reg 18) := by
      have eq := mapping.regs.gprs 10
      rw [root] at eq
      change (m.regs.get? .x10).map id = some (s.reg 18) at eq
      rwa [Option.map_id] at eq
    refine ⟨entry,separate,incoming,valid,?_,writes⟩
    rw [stateAddress,reg];exact h.backup

end Discv5.RecordChange.RISCV64
