import Proofs.Discv5EntrySetX86_64Scalar

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

set_option maxRecDepth 6000

def movePC (s : Cpu) (r : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set r value, rip := pc}

theorem move_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [marked initial.rip i]
      (movePC s dst (s.regs.get src) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_mov_reg_reg .q dst src cursor.live, cursor.pc, site_add _ i j _ edge]
    simp [movePC, Value.writeView_q, Cpu.getReg]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

theorem byte_read_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (ea : Ea) (a : Address) (len : Nat)
    (op : instructionAt i = ⟨.movx .zero .d .b dst (.mem ea),len⟩) (unlocked : ea.lock = false)
    (eff : ea.addr s (s.rip + BitVec.ofNat 64 len) = a)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [.caller ⟨sitePC initial.rip i,len,some (a,1),none⟩]
      (movePC s dst ((s.mem.read a).zeroExtend 64) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_movx_memsrc .zero .d .b dst ea cursor.live unlocked, eff, cursor.pc, site_add _ i j _ edge]
    simp [movePC, Cpu.readMem, Mem.readSize, Mem.readN, Value.writeView, Value.zext,
      Value.trunc, Size.mask, BitVec.zeroExtend]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have b := (s.mem.read a).isLt
    have wide : (s.mem.read a).toNat < 2^64 := by omega
    rw [Nat.mod_eq_of_lt wide]
    have byteMask : 255 % 2^64 = 2^8-1 := by decide
    have dwordMask : 4294967295 % 2^64 = 2^32-1 := by decide
    rw [byteMask, dwordMask]
    change ((s.mem.read a).toNat &&& (2^8-1)) &&& (2^32-1) = (s.mem.read a).toNat
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (by omega)]
  · rw [op]
    change (⟨s.rip,len,some (ea.addr s (s.rip + BitVec.ofNat 64 len),1),none⟩ : Access) = _
    rw [eff, cursor.pc]

theorem word_read_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (ea : Ea) (a : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem ea),len⟩) (unlocked : ea.lock = false)
    (eff : ea.addr s (s.rip + BitVec.ofNat 64 len) = a)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [.caller ⟨sitePC initial.rip i,len,some (a,8),none⟩]
      (movePC s dst (s.mem.readSize .q a) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_mov_reg_mem .q dst ea cursor.live unlocked, eff, cursor.pc, site_add _ i j _ edge]
    simp [movePC, Value.writeView_q]
  · rw [op]
    change (⟨s.rip,len,some (ea.addr s (s.rip + BitVec.ofNat 64 len),8),none⟩ : Access) = _
    rw [eff, cursor.pc]

theorem word_write_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (src : GPR) (ea : Ea) (a : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem ea) (.reg src),len⟩) (unlocked : ea.lock = false)
    (eff : ea.addr s (s.rip+BitVec.ofNat 64 len) = a)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [.caller ⟨sitePC initial.rip i,len,none,some (a,8)⟩]
      {s with rip := sitePC initial.rip j, mem := s.mem.writeSize .q a (s.regs.get src)} := by
  apply retire_at entry cursor
  · rw [op, step_mov_mem_reg .q ea src cursor.live unlocked, eff, cursor.pc, site_add _ i j _ edge]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Cpu.getReg, Value.trunc, Size.mask, mask]
  · rw [op]
    change (⟨s.rip,len,none,some (ea.addr s (s.rip+BitVec.ofNat 64 len),8)⟩ : Access) = _
    rw [eff,cursor.pc]

def incremented (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with regs := s.regs.set r (s.regs.get r + 1#64), flags := Flags.inc .q (s.regs.get r) s.flags, rip := pc}

theorem inc_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.un .inc .q (.reg r),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [marked initial.rip i]
      (incremented s r (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_inc_reg .q r cursor.live, cursor.pc, site_add _ i j _ edge]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [incremented, Cpu.getReg, Value.writeView_q, Flags.addResult, Value.trunc, Size.mask, mask]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

theorem image_after_write {base a val : Address} {width : Nat} {m : Mem}
    (image : ImageLoaded base m)
    (apart : ∀ i < Image.x86_64.length, ∀ j < width,
      base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeN a val width) := by
  have same : memoryImage base (m.writeN a val width) = memoryImage base m := by
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    rw [writeN_outside _ _ _ _ _ (apart i bound)]
  exact same.trans image

end Discv5.EntrySet.X86_64
