import Proofs.Discv5NodeAddRISCV64PeerRAM
import Proofs.Discv5NodeAddRISCV64Store
import Proofs.Discv5SetEndpointRISCV64RegisterPeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord OrdinaryWordWrite)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_patch assignGPR assignGPR_patch
  load_word_result load_byte_result store_word_result mapped_store_byte)
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem load_dword_patch {p : Placement} {initial s t : Machine} {base address peer : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p initial base enr) (stable : Stable p initial s) (outside : PeerOutside p initial base peer)
    (byte : BitVec 8) (src dst : regidx) (imm : BitVec 12)
    (register : decodeGPR s src = some address)
    (loan : SpanOf (Readable p initial) (address + imm.signExtend 64) 8)
    (aligned : (address + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t) :
    (execute_LOAD imm src dst false 8).run (patch s peer byte) =
      .ok (.Retire_Success ()) (patch t peer byte) := by
  let target := address + imm.signExtend 64
  have computed := load_word_result imm src dst (mappedBytes (view p s) target 8)
    (mapped_word_load entry stable src address imm register loan aligned)
  have known := (decodeGPR_patch s src peer byte).trans register
  have read := mapped_word_load entry (patch_stable stable outside.1 byte) src address imm known loan aligned
  have same := patch_loan_bytes (t := s) (byte := byte) outside (addr := target)
    (fun j fit => .inr (.inl (loan j fit)))
  have changed := load_word_result imm src dst (mappedBytes (view p (patch s peer byte)) target 8) read
  rw [same] at changed
  have retire := (EStateM.Result.ok.inj (effect.symm.trans computed)).2
  rw [retire]
  exact changed.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (assignGPR_patch s dst (mappedBytes (view p s) target 8) peer byte))

theorem load_unsigned_byte_patch {p : Placement} {initial s t : Machine} {base address peer : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p initial base enr) (stable : Stable p initial s) (outside : PeerOutside p initial base peer)
    (byte : BitVec 8) (src dst : regidx) (imm : BitVec 12)
    (register : decodeGPR s src = some address)
    (loan : SpanOf (Readable p initial) (address + imm.signExtend 64) 1)
    (effect : (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) t) :
    (execute_LOAD imm src dst true 1).run (patch s peer byte) =
      .ok (.Retire_Success ()) (patch t peer byte) := by
  let target := address + imm.signExtend 64
  have computed := load_byte_result imm src dst ((view p s).byteAt target)
    (mapped_byte_load entry stable src address imm register loan)
  have known := (decodeGPR_patch s src peer byte).trans register
  have read := mapped_byte_load entry (patch_stable stable outside.1 byte) src address imm known loan
  have owns : Readable p initial target := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using loan 0 (by decide)
  have same := patch_loan_byte (t := s) (byte := byte) outside (.inr (.inl owns))
  have changed := load_byte_result imm src dst ((view p (patch s peer byte)).byteAt target) read
  rw [same] at changed
  have retire := (EStateM.Result.ok.inj (effect.symm.trans computed)).2
  rw [retire]
  exact changed.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (assignGPR_patch s dst (((view p s).byteAt target).zeroExtend 64) peer byte))

theorem store_dword_patch {p : Placement} {initial s t : Machine} {base address value peer : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p initial base enr) (stable : Stable p initial s) (outside : PeerOutside p initial base peer)
    (byte : BitVec 8) (src dst : regidx) (imm : BitVec 12)
    (register : decodeGPR s dst = some address) (source : decodeGPR s src = some value)
    (loan : SpanOf (Writable p initial) (address + imm.signExtend 64) 8)
    (aligned : (address + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    (execute_STORE imm src dst 8).run (patch s peer byte) =
      .ok (.Retire_Success ()) (patch t peer byte) := by
  let target := address + imm.signExtend 64
  have ordinary : ∀ m, Stable p initial m → OrdinaryWordWrite m target (p.physical target) := by
    intro m kept
    have attested := entry.platform.writeRAM m kept target 8 (.inr (.inr rfl)) loan aligned
    exact ⟨attested.trans,attested.permit,attested.data,attested.unmasked,
      attested.mstatus,attested.user,attested.translationMode⟩
  have computed := store_word_result src dst imm (ordinary _ stable) aligned register source rfl
  have given := (EStateM.Result.ok.inj (effect.symm.trans computed)).2
  have changed := store_word_result src dst imm (ordinary _ (patch_stable stable outside.1 byte))
    aligned ((decodeGPR_patch s dst peer byte).trans register)
    ((decodeGPR_patch s src peer byte).trans source) rfl
  have disjoint (i : Nat) (fit : i < 8) : p.physical target + BitVec.ofNat 64 i ≠ peer := by
    rw [← entry.platform.writeContiguous target 8 (.inr rfl) loan aligned i fit]
    exact outside.2 _ (.inr (.inr (loan i fit)))
  rw [given]
  exact changed.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
    (writeRAM_patch s (p.physical target) peer byte 8 value disjoint))

theorem store_byte_patch {p : Placement} {initial s t : Machine} {base address value peer : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p initial base enr) (stable : Stable p initial s) (outside : PeerOutside p initial base peer)
    (byte : BitVec 8) (src dst : regidx) (imm : BitVec 12)
    (register : decodeGPR s dst = some address) (source : decodeGPR s src = some value)
    (loan : SpanOf (Writable p initial) (address + imm.signExtend 64) 1)
    (effect : (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) t) :
    (execute_STORE imm src dst 1).run (patch s peer byte) =
      .ok (.Retire_Success ()) (patch t peer byte) := by
  let target := address + imm.signExtend 64
  have ordinary (m : Machine) (kept : Stable p initial m) :=
    byte_write (entry.platform.writeRAM m kept target 1 (.inl rfl) loan (Nat.mod_one _))
  have computed := mapped_store_byte src dst imm (ordinary _ stable) register source rfl
  have given := (EStateM.Result.ok.inj (effect.symm.trans computed)).2
  have changed := mapped_store_byte src dst imm (ordinary _ (patch_stable stable outside.1 byte))
    ((decodeGPR_patch s dst peer byte).trans register)
    ((decodeGPR_patch s src peer byte).trans source) rfl
  have disjoint (i : Nat) (fit : i < 1) : p.physical target + BitVec.ofNat 64 i ≠ peer := by
    have zero : i = 0 := by omega
    subst i
    have owns : Writable p initial target := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using loan 0 fit
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      outside.2 target (.inr (.inr owns))
  rw [given]
  have singleton (m : Machine) :
      Discv5.ENREndpoint.RISCV64.writeRAM m (p.physical target) 1 (value.setWidth 8) =
        patchRAM m (p.physical target) (value.setWidth 8) := by
    simp [Discv5.ENREndpoint.RISCV64.writeRAM, patchRAM,
      Nat.mod_eq_of_lt (p.physical target).isLt]
  exact changed.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (by
    simpa only [singleton] using
      writeRAM_patch s (p.physical target) peer byte 1 (value.setWidth 8) disjoint))

end Discv5.NodeAdd.RISCV64
