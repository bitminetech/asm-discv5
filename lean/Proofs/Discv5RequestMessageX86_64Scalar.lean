import Proofs.Discv5RequestMessageX86_64Ping

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

def incPC (s : Cpu) (dst : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set dst (s.regs.get dst + 1#64)
    flags := Flags.inc .q (s.regs.get dst) s.flags
    rip := pc}

theorem Cursor.incAt {auth : Authority} {initial s : Cpu} {i j : Site} (entry : Entry auth initial)
    (start : Cursor initial i s) (dst : GPR)
    (op : instructionAt i = ⟨.un .inc .q (.reg dst), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := incPC s dst (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_inc_reg .q dst start.live, start.pc, site_add _ i j 3#64 next]
    simp [incPC, Cpu.getReg, Value.writeView_q, Flags.addResult]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc

def zeroPC (s : Cpu) (dst : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set dst 0
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.zeroCounter {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    (start : Cursor initial 27 s) :
    let t := zeroPC s .r13 (sitePC initial.rip 28)
    Replay initial.rip (continuation initial) s [event initial.rip 27] t ∧ Cursor initial 28 t := by
  refine start.scalar (j := 28) entry ?_ rfl rfl rfl ?_
  · change step ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ s = _
    rw [step_xor_reg_reg .d .r13 .r13 start.live, start.pc, site_add _ 27 28 3#64 rfl]
    simp [zeroPC, Cpu.getReg, Value.writeView, Value.trunc]
  · exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc

theorem Cursor.movxAt {auth : Authority} {initial s : Cpu} {i j : Site} (entry : Entry auth initial)
    (start : Cursor initial i s) (width : Size) (dst : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (op : instructionAt i = ⟨.movx .zero .d width dst (.mem ea), len⟩) (unlocked : ea.lock = false)
    (address : ea.addr s (sitePC initial.rip j) = addr)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (Value.writeView .d (s.regs.get dst) (Value.zext width (s.readMem width addr)))
      (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr width.bytes] t ∧ Cursor initial j t := by
  have near : s.rip + BitVec.ofNat 64 len = sitePC initial.rip j := by
    rw [start.pc, site_add _ i j _ next]
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_movx_memsrc .zero .d width dst ea start.live unlocked, near, address]
    rfl
  · unfold readEvent
    rw [op]
    change (⟨s.rip, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), width.bytes), none⟩ : Access) = _
    rw [near, address, start.pc]

def cmpPC (s : Cpu) (left right : GPR) (pc : Address) : Cpu :=
  {s with flags := Flags.sub .q (s.regs.get left) (s.regs.get right) s.flags, rip := pc}

theorem Cursor.cmpAt {auth : Authority} {initial s : Cpu} {i j : Site} (entry : Entry auth initial)
    (start : Cursor initial i s) (left right : GPR)
    (op : instructionAt i = ⟨.bin .cmp .q (.reg left) (.reg right), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := cmpPC s left right (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_cmp_reg_reg .q left right start.live, start.pc, site_add _ i j 3#64 next]
    simp [cmpPC, Cpu.getReg, Value.trunc, Size.mask,
      show ∀ x : Val, x &&& 18446744073709551615#64 = x from fun _ => BitVec.and_allOnes]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc

theorem Cursor.subAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR)
    (op : instructionAt i = ⟨.bin .sub .q (.reg dst) (.reg src), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := arithmetic s .sub dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_sub_reg_reg .q dst src start.live, start.pc, site_add _ i j 3#64 next]
    simp [arithmetic, Cpu.getReg, Value.writeView_q, Flags.subResult]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc

end Discv5.RequestMessage.X86_64
