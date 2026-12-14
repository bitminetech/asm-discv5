import ImportedProofs.Discv5SendWhoareyouRISCV64.SendResult

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

structure QueueImage (base : Addr) (s : CPU) : Prop where
  aligned : base.toNat % 4 = 0
  below : 5696 ≤ base.toNat
  caller : (callerCode base).Valid
  action : (Discv5.Action.RISCV64.callerCode (actionPC base)).Valid
  zero : (Discv5.Action.RISCV64.calleeCode (actionPC base)).Valid
  copy : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid
  callerBytes : ∀ i < Discv5.SendPacket.RISCV64.image.length,
    s.mem.read8 (base + BitVec.ofNat 64 i) = Discv5.SendPacket.RISCV64.image[i]!.toBitVec
  actionBytes : ∀ i < Discv5.Action.RISCV64.image.length,
    s.mem.read8 (actionPC base + BitVec.ofNat 64 i) = Discv5.Action.RISCV64.image[i]!.toBitVec
  zeroBytes : ∀ i < Discv5.Zero.RISCV64.image.length,
    s.mem.read8 (Discv5.Action.RISCV64.target (actionPC base) + BitVec.ofNat 64 i) =
      Discv5.Zero.RISCV64.image[i]!
  copyBytes : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    s.mem.read8 (copyPC base + BitVec.ofNat 64 i.val) = Discv5.Copy.RISCV64.imageBytes[i.val]

theorem QueueImage.native {base : Addr} {s current : CPU} {layout : TranslatedMemory}
    {p : Placement} {child : RegisterMachine}
    (img : QueueImage base s) (state : VirtualState layout child current)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (seen : ∀ a, TextLoan base a → layout.observed a)
    (preserved : ∀ a, TextLoan base a → current.mem.read8 a = s.mem.read8 a) :
    Loaded (view p child) base ∧ Discv5.Action.RISCV64.Loaded p child (actionPC base) ∧
    Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) child
      (Discv5.Action.RISCV64.target (actionPC base)) ∧
    Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC base) child := by
  have byte (a : Addr) (hit : TextLoan base a) :
      (view p child).byteAt a = s.mem.read8 a := by
    change child.mem[(p.physical a).toNat]?.getD 0 = _
    rw [mapping, state.ram a (seen a hit), preserved a hit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have bound : Discv5.SendPacket.RISCV64.image.length ≤ (callerCode base).size := by
      change _ ≤ 124
      decide +kernel
    exact (byte _ (.inl (region_byte img.caller (Nat.lt_of_lt_of_le hi bound)))).trans (img.callerBytes i hi)
  · intro i hi
    have bound : Discv5.Action.RISCV64.image.length ≤
        (Discv5.Action.RISCV64.callerCode (actionPC base)).size := by
      change _ ≤ 120
      decide +kernel
    exact (byte _ (.inr (.inl (.inl (region_byte img.action
      (Nat.lt_of_lt_of_le hi bound)))))).trans (img.actionBytes i hi)
  · intro i hi
    have bound : Discv5.Zero.RISCV64.image.length ≤
        (Discv5.Action.RISCV64.calleeCode (actionPC base)).size := by
      change _ ≤ 16
      decide +kernel
    exact (byte _ (.inr (.inl (.inr (region_byte img.zero
      (Nat.lt_of_lt_of_le hi bound)))))).trans (img.zeroBytes i hi)
  · intro i
    exact (byte _ (.inr (.inr (region_byte img.copy i.isLt)))).trans (img.copyBytes i)

theorem queue_copy_address (binary : Binary) (base : Addr) :
    copyPC (Callee.sendPacket.target binary base) = Callee.copyHeader.target binary base := by
  unfold copyPC Callee.target
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply congrArg (fun offset => base + offset)
  cases binary <;> decide +kernel

end Discv5.SendWhoareyou.RISCV64
