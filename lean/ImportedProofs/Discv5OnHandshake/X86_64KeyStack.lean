import ImportedProofs.Discv5OnHandshake.X86_64KeyTrace

namespace Discv5.DeriveKeys.X86_64
open X86
open OnMessagePacket (Retained retained_outside callSP childArea)

theorem held_outside {l : SendMessage.Layout} {d : SendMessage.Input}
    {s : Cpu} {p : Address} (v : l.Valid d) (arch : l.isa = .x86_64)
    (ptr : s.regs.get .rsp = callSP l) (h : Retained l p) : ¬(stack s).Contains p := by
  have before := retained_outside (depth := 2080) v (by decide) ptr h
  have eq : frameSP s - 1272#64 = s.regs.get .rsp - 2080#64 := by
    change s.regs.get .rsp - 808#64 - 1272#64 = _
    rw [BitVec.sub_sub]; rfl
  rw [stack,eq]
  have link : ¬(Crypto.Baseline.Region.mk (callSP l) 8).Contains p := by
    rcases h with data | saved
    · exact fun a => OnMessagePacket.packet_stack v data ((OnHandshake.link_region v arch).2 _ a)
    · have bytes : l.linkBytes = 8 := by simp [SendMessage.Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
      rw [← bytes]
      exact OnMessagePacket.saves_call v saved
  have room := (OnMessagePacket.local_slice (depth := 2080) v (by decide) ptr).1
  have start : (s.regs.get .rsp - 2080#64).toNat = (s.regs.get .rsp).toNat - 2080 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room)]
    rfl
  rw [← ptr] at link
  change ¬(Crypto.Baseline.Region.mk (s.regs.get .rsp - 2080#64) 2080).Contains p at before
  simp only [Crypto.Baseline.Region.Contains] at link before ⊢
  omega

end Discv5.DeriveKeys.X86_64
