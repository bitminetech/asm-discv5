import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord OrdinaryWordWrite word_regs)
open Discv5.SetEndpoint.RISCV64
  (decodeGPR assignGPR_stack regNumber load_word_result load_byte_result store_word_result mapped_store_byte)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem load_word_frame {p : Placement} {initial s t : Machine} {base address : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {src dst : regidx} {imm : BitVec 12}
    (register : decodeGPR s src = some address) (allowed : regNumber dst ≠ 3 ∧ regNumber dst ≠ 4)
    (stack : regNumber dst ≠ 2)
    (loan : SpanOf (Readable p initial) (address + imm.signExtend 64) 8)
    (aligned : (address + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  have computed := load_word_result imm src dst (mappedBytes (view p s) (address + imm.signExtend 64) 8)
    (mapped_word_load entry frame.1 src address imm register loan aligned)
  rw [(EStateM.Result.ok.inj (effect.symm.trans computed)).2]
  exact ⟨frame.assign dst _ allowed, by rw [assignGPR_stack, if_neg stack]⟩

theorem load_byte_frame {p : Placement} {initial s t : Machine} {base address : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {src dst : regidx} {imm : BitVec 12}
    (register : decodeGPR s src = some address) (allowed : regNumber dst ≠ 3 ∧ regNumber dst ≠ 4)
    (stack : regNumber dst ≠ 2)
    (loan : SpanOf (Readable p initial) (address + imm.signExtend 64) 1)
    (effect : (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  have computed := load_byte_result imm src dst ((view p s).byteAt (address + imm.signExtend 64))
    (mapped_byte_load entry frame.1 src address imm register loan)
  rw [(EStateM.Result.ok.inj (effect.symm.trans computed)).2]
  exact ⟨frame.assign dst _ allowed, by rw [assignGPR_stack, if_neg stack]⟩

theorem store_word_frame {p : Placement} {initial s t : Machine} {base address value : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {src dst : regidx} {imm : BitVec 12}
    (register : decodeGPR s dst = some address) (source : decodeGPR s src = some value)
    (loan : SpanOf (Writable p initial) (address + imm.signExtend 64) 8)
    (aligned : (address + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let target := address + imm.signExtend 64
  have ram := entry.platform.writeRAM s frame.1 target 8 (.inr (.inr rfl)) loan aligned
  have ordinary : OrdinaryWordWrite s target (p.physical target) :=
    ⟨ram.trans,ram.permit,ram.data,ram.unmasked,ram.mstatus,ram.user,ram.translationMode⟩
  have computed := store_word_result src dst imm ordinary aligned register source rfl
  rw [(EStateM.Result.ok.inj (effect.symm.trans computed)).2]
  exact ⟨Frame.patchWord entry frame value loan aligned, by rw [word_regs]⟩

theorem store_byte_frame {p : Placement} {initial s t : Machine} {base address value : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {src dst : regidx} {imm : BitVec 12}
    (register : decodeGPR s dst = some address) (source : decodeGPR s src = some value)
    (loan : SpanOf (Writable p initial) (address + imm.signExtend 64) 1)
    (effect : (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let target := address + imm.signExtend 64
  have ordinary := byte_write (entry.platform.writeRAM s frame.1 target 1 (.inl rfl) loan (Nat.mod_one _))
  have computed := mapped_store_byte src dst imm ordinary register source rfl
  rw [(EStateM.Result.ok.inj (effect.symm.trans computed)).2]
  have owns : Writable p initial target := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using loan 0 (by decide)
  exact ⟨frame.patchByte entry owns _, rfl⟩

end Discv5.NodeAdd.RISCV64
