import ImportedProofs.Discv5SendWhoareyouX86_64.MaskDeterministic

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Discv5.Copy.X86_64 (readBytes)

structure SendLayout (original child : Cpu) : Prop where
  stack : child.regs.rsp = original.regs.rsp - 64#64
  context : child.regs.rdi = original.regs.rdi
  endpoint : child.regs.rsi = original.regs.rsi + 32#64
  length : Discv5.SendPacket.X86_64.packetLength child = 63

theorem send_stack_regions {original child : Cpu} (layout : SendLayout original child) :
    Discv5.SendPacket.X86_64.stack child = discv5Region (regionSlice (privateStack original) 1360 64) ∧
    Discv5.SendPacket.X86_64.actionStack child = discv5Region (regionSlice (privateStack original) 1296 64) ∧
    Discv5.SendPacket.X86_64.returnSlot child = discv5Region (regionSlice (privateStack original) 1424 8) := by
  simp only [Discv5.SendPacket.X86_64.stack, Discv5.SendPacket.X86_64.actionStack,
    Discv5.SendPacket.X86_64.returnSlot, discv5Region, regionSlice, privateStack, layout.stack,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

theorem send_data_regions {original child : Cpu} (layout : SendLayout original child) :
    Discv5.SendPacket.X86_64.endpoint child = discv5Region (regionSlice (challengeRegion original) 32 32) ∧
    Discv5.SendPacket.X86_64.lengthWord child = discv5Region (regionSlice (scratchRegion original) 6792 8) ∧
    Discv5.SendPacket.X86_64.input child = discv5Region (regionSlice (scratchRegion original) 6800 63) := by
  simp only [Discv5.SendPacket.X86_64.endpoint, Discv5.SendPacket.X86_64.lengthWord,
    Discv5.SendPacket.X86_64.lengthField, Discv5.SendPacket.X86_64.input,
    Discv5.SendPacket.X86_64.packetBase, discv5Region, regionSlice, scratchRegion, challengeRegion,
    layout.context, layout.endpoint, layout.length, BitVec.add_assoc]
  simp

theorem send_inputs {original child : Cpu} {challenge : Challenge}
    (initial : ChallengeLoan original challenge) (layout : SendLayout original child)
    (borrowed : ∀ p, (challengeRegion original).Contains p → child.mem.read p = original.mem.read p)
    (wire : readBytes child.mem (original.regs.rdi + 6800#64) 63 =
      challenge.wireBytes.data.toList.map UInt8.toBitVec) :
    Discv5.SendPacket.X86_64.Inputs child challenge.destination challenge.padding challenge.wireBytes := by
  obtain ⟨endpoint, _, source⟩ := send_data_regions layout
  apply enqueue_input child challenge initial.target _ layout.length
  · rw [source]
    exact wire
  · intro i
    rw [endpoint]
    change child.mem.read (original.regs.rsi + 32#64 + BitVec.ofNat 64 i.val) = _
    have within := Crypto.ARM64.Imported.caller_region_contains_offset
      (challengeRegion original) initial.valid (32 + i.val) (by change 32 + i.val < 136; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at within
    exact (borrowed _ within).trans (initial.endpoint i)

end Discv5.SendWhoareyou.X86_64
