import Proofs.Discv5RequestEndX86_64Table

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

private theorem octet_read (m : Mem) (a : Val) :
    m.readSize .b a = (m.read a).zeroExtend 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.zeroExtend]

private theorem octet_write (v : BitVec 8) (old : Val) :
    Value.writeView .d old (Value.zext .b (v.zeroExtend 64)) = v.zeroExtend 64 := by
  have range := v.isLt
  apply BitVec.eq_of_toNat_eq
  change (v.setWidth 64 &&& 255#64 &&& 4294967295#64).toNat = (v.setWidth 64).toNat
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show v.toNat < 2^64 by omega)]
  change (v.toNat &&& (2^8-1)) &&& (2^32-1) = v.toNat
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow range,
    Nat.and_two_pow_sub_one_of_lt_two_pow (show v.toNat < 2^32 by omega)]

theorem Cursor.load8 {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.movx .zero .d .b dst (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := movePC s dst ((s.mem.read addr).zeroExtend 64) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 1] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_movx_memsrc .zero .d .b dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    rw [Cpu.readMem,octet_read,octet_write]; rfl
  · unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr, start.pc]

def putOctet (s : Cpu) (pc addr val : Address) : Cpu :=
  {s with rip := pc, mem := s.mem.writeSize .b addr (Value.trunc .b val)}

private theorem octet_imm (s : Cpu) (len : Nat) (ea : Ea) (value : Val)
    (live : s.ms = none) (unlocked : ea.lock = false) :
    step ⟨.mov .b (.mem ea) (.imm value), len⟩ s =
      putOctet s (s.rip + BitVec.ofNat 64 len) (ea.addr s (s.rip + BitVec.ofNat 64 len)) value := by
  simp [step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, putOctet]

theorem Cursor.store8 {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (off addr val : Address) (len : Nat)
    (address : s.regs.get dst + off = addr)
    (op : instructionAt i = ⟨.mov .b (.mem (relative dst off)) (.imm val),len⟩ ∨
      ∃ src, instructionAt i = ⟨.mov .b (.mem (relative dst off)) (.reg src),len⟩ ∧ s.regs.get src = val)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (sep : ∀ z < 1, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putOctet s (sitePC initial.rip j) addr val
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (addr,1)⟩] t ∧
    Cursor initial j t := by
  have ea : (relative dst off).addr s (s.rip + BitVec.ofNat 64 len) = addr := by
    simpa [Ea.addr,Ea.offset,relative] using address
  have stepAt : step (instructionAt i) s = putOctet s (sitePC initial.rip j) addr val := by
    rcases op with op | ⟨src,op,value⟩
    · rw [op,octet_imm _ _ _ _ start.live rfl,ea,start.pc,site_add _ i j _ edge]
    · rw [op,step_mov_mem_reg .b _ src start.live rfl,ea,start.pc,site_add _ i j _ edge]
      simp [putOctet,Cpu.getReg,value]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,none,some (addr,1)⟩ := by
    rcases op with op | ⟨src,op,_⟩ <;> rw [op] <;>
      change (⟨s.rip,len,none,some ((relative dst off).addr s (s.rip+BitVec.ofNat 64 len),1)⟩ : Access) = _ <;>
      rw [ea,start.pc]
  refine ⟨start.instruction entry stepAt obs,rfl,start.live,?_⟩
  change memoryImage initial.rip (s.mem.writeSize .b addr (Value.trunc .b val)) = Image.x86_64
  rw [← start.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  apply writeN_outside
  intro z hz eq
  exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

end Discv5.RequestEnd.X86_64
