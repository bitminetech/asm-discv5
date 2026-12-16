import Proofs.Discv5NodesRecordX86_64DistanceLoan

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem Cursor.movxAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (width : Size) (dst : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (size : width = .b ∨ width = .w)
    (op : instructionAt i = ⟨.movx .zero .d width dst (.mem ea), len⟩) (unlocked : ea.lock = false)
    (address : ea.addr s (sitePC initial.rip j) = addr)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (Value.writeView .d (s.regs.get dst) (Value.zext width (s.readMem width addr)))
      (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,some (addr,width.bytes),none⟩] t ∧
      Cursor initial j t := by
  have near : s.rip + BitVec.ofNat 64 len = sitePC initial.rip j := by
    rw [start.pc, site_add _ i j _ next]
  intro t
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_movx_memsrc .zero .d width dst ea start.live unlocked, near, address]
    rfl
  · rw [op]
    rcases size with rfl | rfl
    · change (⟨s.rip,len,some (ea.addr s (s.rip+BitVec.ofNat 64 len),1),none⟩ : Access) = _
      rw [near,address,start.pc]
      rfl
    · change (⟨s.rip,len,some (ea.addr s (s.rip+BitVec.ofNat 64 len),2),none⟩ : Access) = _
      rw [near,address,start.pc]
      rfl

private theorem loaded_halfword (old x : Address) :
    Value.writeView .d old (Value.zext .w x) = (x.truncate 16).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (x.toNat &&& (2^16-1) &&& (2^32-1)) = ((x.setWidth 16).setWidth 64).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have small := Nat.mod_lt x.toNat (show 0 < 2^16 by decide)
  rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 16 < 2^32 by omega),
    Nat.mod_eq_of_lt (show x.toNat % 2 ^ 16 < 2^64 by omega)]

private theorem loaded_octet (old x : Address) :
    Value.writeView .d old (Value.zext .b x) = (x.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (x.toNat &&& (2^8-1) &&& (2^32-1)) = ((x.setWidth 8).setWidth 64).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have small := Nat.mod_lt x.toNat (show 0 < 2^8 by decide)
  rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 8 < 2^32 by omega),
    Nat.mod_eq_of_lt (show x.toNat % 2 ^ 8 < 2^64 by omega)]

theorem load_count (s : Cpu) (p : Address) :
    Value.writeView .d s.regs.rcx (Value.zext .b (s.readMem .b p)) = (s.mem.read p).zeroExtend 64 := by
  rw [loaded_octet]
  change ((s.mem.readN p 1).setWidth 8).setWidth 64 = _
  simp only [Mem.readN,Val]
  rw [show ((0 : BitVec 64) <<< 8) = 0#64 by rfl,BitVec.zero_or,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),BitVec.setWidth_eq]

theorem load_half (s : Cpu) (p : Address) :
    Value.writeView .d s.regs.r8 (Value.zext .w (s.readMem .w p)) = half s.mem.read p := by
  rw [loaded_halfword]
  change ((s.mem.readN p 2).setWidth 16).setWidth 64 = _
  simp only [Mem.readN,Val,half]
  rw [show ((0 : BitVec 64) <<< 8) = 0#64 by rfl,BitVec.zero_or,OnAddNode.pack_low,
    BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),BitVec.setWidth_eq]

end Discv5.NodesRecord.X86_64
