import Proofs.Discv5HandleMessageX86_64Link

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

def readEvent (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  ⟨sitePC base i, (instructionAt i).len, some (addr, width), none⟩
def writeEvent (base : Address) (i : Site) (addr : Address) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, some (addr, 8)⟩

private theorem relative_offset (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).offset s pc = s.regs.get r + delta := by
  simp [Ea.offset, relative]

theorem relative_addr (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta :=
  relative_offset s r delta pc

theorem Cursor.loadAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let addr := s.regs.get src + delta
    let t := movePC s dst (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_ fixed,rfl,start.live,start.image⟩
  · rw [op, step_mov_reg_mem .q dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr, start.pc, Size.bytes]

def addRegister (s : Cpu) (dst : GPR) (amount pc : Address) : Cpu :=
  {s with
    regs := s.regs.set dst (s.regs.get dst + amount)
    flags := Flags.add .q (s.regs.get dst) amount s.flags
    rip := pc}

theorem Cursor.addAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (amount : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .add .q (.reg dst) (.imm amount), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := addRegister s dst amount (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = addRegister s dst amount (sitePC initial.rip j) := by
    rw [op, Discv5.Bucket.X86_64.immediate_add _ _ _ _ start.live, start.pc, site_add _ i j _ next]
    simp [addRegister, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs fixed, ⟨rfl, start.live, start.image⟩⟩

theorem Cursor.immAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := movePC s dst (Value.trunc .d value) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = movePC s dst (Value.trunc .d value) (sitePC initial.rip j) := by
    rw [op, step_mov_reg_imm .d dst value start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs fixed, ⟨rfl, start.live, start.image⟩⟩


def putWord (s : Cpu) (pc addr val : Address) : Cpu :=
  {s with rip := pc, mem := s.mem.writeSize .q addr val}

theorem Cursor.store {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (off addr val : Address) (len : Nat)
    (address : s.regs.get dst + off = addr)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst off)) (.imm val),len⟩ ∨
      ∃ src, instructionAt i = ⟨.mov .q (.mem (relative dst off)) (.reg src),len⟩ ∧ s.regs.get src = val)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) (fixed : i.val ≠ 26 := by decide) :
    let t := putWord s (sitePC initial.rip j) addr val
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (addr,8)⟩] t ∧
    Cursor initial j t := by
  have ea : (relative dst off).addr s (s.rip + BitVec.ofNat 64 len) = addr := by
    simpa [Ea.addr,Ea.offset,relative] using address
  have stepAt : step (instructionAt i) s = putWord s (sitePC initial.rip j) addr val := by
    rcases op with op | ⟨src,op,value⟩
    · rw [op,ENREndpoint.X86_64.step_storeImm _ _ _ _ start.live rfl,ea,start.pc,site_add _ i j _ edge]
      rfl
    · rw [op,step_mov_mem_reg .q _ src start.live rfl,ea,start.pc,site_add _ i j _ edge]
      simp [putWord,Cpu.getReg,value]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,none,some (addr,8)⟩ := by
    rcases op with op | ⟨src,op,_⟩ <;> rw [op] <;>
      change (⟨s.rip,len,none,some ((relative dst off).addr s (s.rip+BitVec.ofNat 64 len),8)⟩ : Access) = _ <;>
      rw [ea,start.pc]
  refine ⟨start.instruction entry stepAt obs fixed,rfl,start.live,?_⟩
  change memoryImage initial.rip (s.mem.writeSize .q addr val) = Image.x86_64
  rw [← start.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  split
  · rfl
  apply congrArg UInt8.ofBitVec
  apply writeN_outside
  intro z hz eq
  exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

end Discv5.HandleMessage.X86_64
