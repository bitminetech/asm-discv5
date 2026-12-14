import ImportedProofs.Discv5PacketDecode.RISCV64.MaskDescriptorEncoding
import ImportedProofs.Discv5PacketDecode.RISCV64.CtrMask
import ImportedProofs.Discv5PacketDecode.RISCV64.CopyCall

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.Reseed.RISCV64 (wordFold read_wordFold)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem mask_copied_descriptor {linked : LinkedImage} {layout : Discv5.Reseed.RISCV64.TranslatedMemory}
    {ordinary : Addr → Prop} {s args out : CPU} {ready final : Crypto.RISCV64.SailPort.RegisterMachine}
    {packet : ByteArray}
    (n : s.reg 5 = BitVec.ofNat 64 (maskInputValue packet).bytes.size)
    (source : Bytes (descriptorMemory s) (s.reg 20 + 16#64) (masked packet))
    (dst : args.reg 10 = s.reg 2 + 136#64) (src : args.reg 11 = s.reg 20 + 16#64)
    (count : (args.reg 12).toNat = (maskInputValue packet).bytes.size)
    (mem : args.mem = descriptorMemory s)
    (result : Discv5.MessageDecrypt.RISCV64.CopyResult (copyProfile linked) layout ordinary args out ready final) :
    EncodedByteList out.mem (s.reg 2 + 112#64) (maskInputValue packet) ∧
    out.mem.read64 (s.reg 2 + 632#64) = 520#64 := by
  have fields := descriptor_memory_fields s
  have hold (slot : Nat) (within : slot = 112 ∨ slot = 120 ∨ slot = 128 ∨ slot = 632) :
      out.mem.read64 (s.reg 2 + BitVec.ofNat 64 slot) =
        (descriptorMemory s).read64 (s.reg 2 + BitVec.ofNat 64 slot) := by
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro j
    rw [← mem]
    apply result.outside
    intro i hi
    change i < (args.reg 12).toNat at hi
    rw [count] at hi
    rw [dst]
    have fit : i < 496 := by
      rw [mask_input_length] at hi
      exact Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    intro same
    rw [BitVec.add_assoc, BitVec.add_assoc] at same
    have eq : BitVec.ofNat 64 slot + BitVec.ofNat 64 j.val = 136#64 + BitVec.ofNat 64 i :=
      (BitVec.add_right_inj (s.reg 2)).mp same
    have nat := congrArg BitVec.toNat eq
    have jb := j.isLt
    change j.val < 8 at jb
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at nat
    rcases within with rfl | rfl | rfl | rfl
    all_goals
      omega
  refine ⟨⟨(hold 112 (by decide)).trans fields.1, ?_, ?_, ?_⟩,
    (hold 632 (by decide)).trans fields.2.2.2.1⟩
  · change out.mem.read64 (s.reg 2 + 112#64 + 8#64) = 24#64
    rw [BitVec.add_assoc]
    exact (hold 120 (by decide)).trans fields.2.1
  · change out.mem.read64 (s.reg 2 + 112#64 + 16#64) = BitVec.ofNat 64 (maskInputValue packet).bytes.size
    rw [BitVec.add_assoc, ← n]
    exact (hold 128 (by decide)).trans fields.2.2.1
  · intro i
    have fits : i.val < (masked packet).length := by
      have h := i.isLt
      change i.val < (masked packet).toArray.size at h
      rwa [List.size_toArray] at h
    have copied := result.copied i.val (by rw [count]; exact i.isLt)
    change out.mem.read8 (args.reg 10 + BitVec.ofNat 64 i.val) =
      args.mem.read8 (args.reg 11 + BitVec.ofNat 64 i.val) at copied
    rw [dst, src, mem, source i.val fits] at copied
    change out.mem.read8 (s.reg 2 + 112#64 + BitVec.ofNat 64 (24 + i.val)) = _
    rw [getElem!_pos (maskInputValue packet).bytes i.val i.isLt, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [BitVec.add_assoc (s.reg 2) 112#64 24#64]
    simpa [maskInputValue] using copied

end Discv5.PacketDecode.RISCV64
