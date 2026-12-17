import Proofs.Discv5RequestStartX86_64Init

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative writeWord)
open Discv5.Bucket.X86_64 (writeN_outside offset_in)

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
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := movePC s dst (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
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
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := addRegister s dst amount (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = addRegister s dst amount (sitePC initial.rip j) := by
    rw [op, Discv5.Bucket.X86_64.immediate_add _ _ _ _ start.live, start.pc, site_add _ i j _ next]
    simp [addRegister, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

theorem Cursor.immAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (Value.trunc .d value) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = movePC s dst (Value.trunc .d value) (sitePC initial.rip j) := by
    rw [op, step_mov_reg_imm .d dst value start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩


def table (base root : Address) (s : Cpu) :=
  let t := movePC s .r14 root (sitePC base 13)
  let u := addRegister t .r14 233136 (sitePC base 14)
  movePC u .rcx 32 (sitePC base 15)

def tableTrace (base work : Address) : List Access :=
  [readEvent base 12 (work+8) 8,event base 13,event base 14]

theorem table_run {initial s : Cpu} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 12 s)
    (arg : s.regs.r15 = work) (word : s.mem.readSize .q (work+8) = root) :
    Replay initial.rip (continuation initial) s (tableTrace initial.rip work) (table initial.rip root s) ∧
      Cursor initial 15 (table initial.rip root s) := by
  have load := cur.loadAt (j := 13) entry .r14 .r15 8 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,word] at load
  obtain ⟨b,cu⟩ := load.2.addAt (j := 14) entry .r14 233136 7 rfl rfl
  obtain ⟨d,cv⟩ := cu.immAt (j := 15) entry .rcx 32 5 rfl rfl
  exact ⟨load.1.append (b.append d),cv⟩

end Discv5.RequestStart.X86_64
