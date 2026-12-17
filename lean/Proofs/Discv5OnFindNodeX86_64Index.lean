import Proofs.Discv5OnFindNodeX86_64Word

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.X86_64 (offset_in writeN_outside)

def indexed (src index : GPR) (delta : Address) : Ea :=
  {base := some src, index := some index, scale := .s8, disp := delta}

theorem indexed_addr (s : Cpu) (r index : GPR) (delta pc : Address) :
    (indexed r index delta).addr s pc = s.regs.get r + delta + (s.regs.get index <<< 3) := by
  simp [indexed,Ea.addr,Ea.offset]
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_assoc,BitVec.add_comm _ delta,← BitVec.add_assoc]
  rfl

theorem Cursor.loadIndex {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src idx : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem (indexed src idx delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta + (s.regs.get idx <<< 3)
    let t := movePC s dst (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_mov_reg_mem .q dst _ start.live rfl, indexed_addr,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, indexed_addr, start.pc, Size.bytes]

theorem Cursor.storeIndex {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst idx : GPR) (off addr val : Address) (len : Nat)
    (address : s.regs.get dst + off + (s.regs.get idx <<< 3) = addr)
    (op : instructionAt i = ⟨.mov .q (.mem (indexed dst idx off)) (.imm val),len⟩ ∨
      ∃ src, instructionAt i = ⟨.mov .q (.mem (indexed dst idx off)) (.reg src),len⟩ ∧ s.regs.get src = val)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.rip j) addr val
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (addr,8)⟩] t ∧
    Cursor initial j t := by
  have ea : (indexed dst idx off).addr s (s.rip + BitVec.ofNat 64 len) = addr := by
    exact (indexed_addr _ _ _ _ _).trans address
  have stepAt : step (instructionAt i) s = putWord s (sitePC initial.rip j) addr val := by
    rcases op with op | ⟨src,op,value⟩
    · rw [op,ENREndpoint.X86_64.step_storeImm _ _ _ _ start.live rfl,ea,start.pc,site_add _ i j _ edge]
      rfl
    · rw [op,step_mov_mem_reg .q _ src start.live rfl,ea,start.pc,site_add _ i j _ edge]
      simp [putWord,Cpu.getReg,value]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,none,some (addr,8)⟩ := by
    rcases op with op | ⟨src,op,_⟩ <;> rw [op] <;>
      change (⟨s.rip,len,none,some ((indexed dst idx off).addr s (s.rip+BitVec.ofNat 64 len),8)⟩ : Access) = _ <;>
      rw [ea,start.pc]
  refine ⟨start.instruction entry stepAt obs,rfl,start.live,?_⟩
  change memoryImage initial.rip (s.mem.writeSize .q addr val) = Image.x86_64
  rw [← start.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  apply writeN_outside
  intro z hz eq
  exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

end Discv5.OnFindNode.X86_64
