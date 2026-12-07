import Proofs.Discv5ENRTextDecodeX86_64Step

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

private theorem readOnly {base : Address} {i next : Fin 119} {s t : Cpu}
    (start : Cursor base i s) {event : Access} (observeEq : observe (instructionAt i) s = event)
    (noWrite : event.write = none) (stepEq : retire i s = t)
    (ip : t.rip = sitePC base next) (memory : t.mem = s.mem)
    (frame : protectedEnvironment t = protectedEnvironment s) :
    Retires base s [event] t ∧ Cursor base next t := by
  have writeEq : write s.mem event = s.mem := by simp [write,noWrite]
  have effect : Effect s (retire i s) (sitePC base next) t.regs event := by
    rw [stepEq]
    exact ⟨ip,rfl,frame,memory.trans writeEq.symm⟩
  have result := goto start t.regs event effect observeEq (writeEq.symm ▸ start.loaded)
  rwa [stepEq] at result

private theorem observePlain {base : Address} {i : Fin 119} {s : Cpu} (start : Cursor base i s)
    {len : Nat} (observeEq : observe (instructionAt i) s = ⟨s.rip,len,none,none⟩) :
    observe (instructionAt i) s = plain base offsets[i.val]! len := by
  rw [observeEq,start.rip]
  rfl

theorem moveReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (dst src : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.mov sz (.reg dst) (.reg src),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := update s dst (Value.writeView sz (s.regs.get dst) (s.getReg sz src)) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; cases sz <;> rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_mov_reg_reg _ _ _ start.live,pc]
    rfl
  · rfl
  · rfl
  · exact update_frame _ _ _ _ permit

theorem moveImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (dst : GPR) (v : Address) (len : Nat)
    (instr : instructionAt i = ⟨.mov sz (.reg dst) (.imm v),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := update s dst (Value.writeView sz (s.regs.get dst) (Value.trunc sz v)) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; cases sz <;> rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_mov_reg_imm _ _ _ start.live,pc]
    rfl
  · rfl
  · rfl
  · exact update_frame _ _ _ _ permit

theorem moveLoad {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (dst : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (instr : instructionAt i = ⟨.mov sz (.reg dst) (.mem ea),len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next)
    (address : ea.addr s (sitePC base next) = addr) (permit : allowed dst = true) :
    let t := update s dst (Value.writeView sz (s.regs.get dst) (s.mem.readSize sz addr)) (sitePC base next)
    Retires base s [reading base offsets[i.val]! len addr sz.bytes] t ∧ Cursor base next t := by
  have obs : observe (instructionAt i) s = reading base offsets[i.val]! len addr sz.bytes := by
    rw [instr]
    cases sz <;>
      first | (change Access.mk s.rip len (some (ea.addr s (s.rip+BitVec.ofNat 64 len),_)) none = _;
               rw [pc,address,start.rip]; rfl)
            | rfl
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_mov_reg_mem _ _ _ start.live unlocked,pc,address]
    rfl
  · rfl
  · rfl
  · exact update_frame _ _ _ _ permit

theorem compareImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (r : GPR) (v : Address) (len : Nat)
    (instr : instructionAt i = ⟨.bin .cmp sz (.reg r) (.imm v),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) :
    let t := { (advance s (sitePC base next)) with flags := Flags.sub sz (s.getReg sz r) (Value.trunc sz v) s.flags }
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; cases sz <;> rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_cmp_reg_imm _ _ _ start.live,pc]
    rfl
  · rfl
  · rfl
  · rfl

theorem addReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (dst src : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.bin .add sz (.reg dst) (.reg src),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := updateFlags s dst
      (Value.writeView sz (s.regs.get dst) (Flags.addResult sz (s.getReg sz dst) (s.getReg sz src)))
      (Flags.add sz (s.getReg sz dst) (s.getReg sz src) s.flags) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_add_reg_reg _ _ _ start.live,pc]
    rfl
  · rfl
  · rfl
  · exact updateFlags_frame _ _ _ _ _ permit rfl

theorem compareMemImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (ea : Ea) (len : Nat) (addr v : Address)
    (instr : instructionAt i = ⟨.bin .cmp sz (.mem ea) (.imm v),len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next)
    (address : ea.addr s (sitePC base next) = addr) :
    let t := { (advance s (sitePC base next)) with flags := Flags.sub sz (s.mem.readSize sz addr) (Value.trunc sz v) s.flags }
    Retires base s [reading base offsets[i.val]! len addr sz.bytes] t ∧ Cursor base next t := by
  have obs : observe (instructionAt i) s = reading base offsets[i.val]! len addr sz.bytes := by
    rw [instr]
    change Access.mk s.rip len (some (ea.addr s (s.rip+BitVec.ofNat 64 len),sz.bytes)) none = _
    rw [pc,address,start.rip]
    rfl
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_cmp_mem_imm _ _ _ start.live unlocked,pc,address]
    rfl
  · rfl
  · rfl
  · rfl

theorem compareReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (r q : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.bin .cmp sz (.reg r) (.reg q),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) :
    let t := { (advance s (sitePC base next)) with flags := Flags.sub sz (s.getReg sz r) (s.getReg sz q) s.flags }
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_cmp_reg_reg _ _ _ start.live,pc]
    rfl
  · rfl
  · rfl
  · rfl

theorem lea {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (sz : Size) (dst : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (instr : instructionAt i = ⟨.lea sz dst ea,len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next)
    (address : ea.offset s (sitePC base next) = addr) (permit : allowed dst = true) :
    let t := update s dst (Value.writeView sz (s.regs.get dst) addr) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_lea _ _ _ start.live unlocked,pc,address]
    rfl
  · rfl
  · rfl
  · exact update_frame _ _ _ _ permit

theorem loadByteValue (s : Cpu) (r : GPR) (addr : Address) :
    Value.writeView .d (s.regs.get r) (Value.zext .b (s.readMem .b addr)) =
      (s.mem.read addr).zeroExtend 64 := by
  let byte := s.mem.read addr
  have one : s.mem.readN addr 1 = byte.zeroExtend 64 := by
    change ((0#64 <<< (8:Nat)) ||| byte.zeroExtend 64) = _
    rw [BitVec.zero_shiftLeft,BitVec.zero_or]
  change Value.trunc .d (Value.zext .b (s.mem.readN addr 1)) = _
  rw [one]
  have range := byte.isLt
  apply BitVec.eq_of_toNat_eq
  change (byte.setWidth 64 &&& 255#64 &&& 4294967295#64).toNat = (byte.setWidth 64).toNat
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]
  change (byte.toNat &&& (2^8-1)) &&& (2^32-1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow range,
    Nat.and_two_pow_sub_one_of_lt_two_pow (show byte.toNat < 2^32 by omega)]

theorem loadByte {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (instr : instructionAt i = ⟨.movx .zero .d .b dst (.mem ea),len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next)
    (address : ea.addr s (sitePC base next) = addr) (permit : allowed dst = true) :
    let t := update s dst (Value.writeView .d (s.regs.get dst) (Value.zext .b (s.readMem .b addr))) (sitePC base next)
    Retires base s [reading base offsets[i.val]! len addr 1] t ∧ Cursor base next t := by
  have obs : observe (instructionAt i) s = reading base offsets[i.val]! len addr 1 := by
    rw [instr]
    change Access.mk s.rip len (some (ea.addr s (s.rip+BitVec.ofNat 64 len),1)) none = _
    rw [pc,address,start.rip]
    rfl
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_movx_memsrc _ _ _ _ _ start.live unlocked,pc,address]
    rfl
  · rfl
  · rfl
  · exact update_frame _ _ _ _ permit

theorem increment {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.un .inc .q (.reg dst),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := updateFlags s dst (s.regs.get dst + 1#64)
      (Flags.inc .q (s.regs.get dst) s.flags) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_inc_reg _ _ start.live,pc]
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have add : Flags.addResult .q (s.regs.get dst) 1 = s.regs.get dst + 1#64 := wide _
    rw [view,add]
    rfl
  · rfl
  · rfl
  · exact updateFlags_frame _ _ _ _ _ permit rfl

def logicUpdate (s : Cpu) (sz : Size) (dst : GPR) (value pc : Address) : Cpu :=
  { (updateFlags s dst value (Flags.logic sz value (s.oracle.bits s.oracle.cursor) s.flags) pc) with
    oracle := { s.oracle with cursor := s.oracle.cursor+1 } }

theorem addImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (v : Address) (len : Nat)
    (instr : instructionAt i = ⟨.bin .add .q (.reg dst) (.imm v),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := updateFlags s dst (s.regs.get dst + v) (Flags.add .q (s.regs.get dst) v s.flags) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr]
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have iv : Value.trunc .q v = v := wide _
    have add : Flags.addResult .q (s.regs.get dst) v = s.regs.get dst + v := wide _
    simp [step,Cpu.stopped,start.live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Value.writeView,view,iv,add,
      updateFlags,update,pc]
  · rfl
  · rfl
  · exact updateFlags_frame _ _ _ _ _ permit rfl

theorem subImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (v : Address) (len : Nat)
    (instr : instructionAt i = ⟨.bin .sub .q (.reg dst) (.imm v),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := updateFlags s dst (s.regs.get dst - v) (Flags.sub .q (s.regs.get dst) v s.flags) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_sub_reg_imm _ _ _ start.live,pc]
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have iv : Value.trunc .q v = v := wide _
    have sub : Flags.subResult .q (s.regs.get dst) v = s.regs.get dst - v := wide _
    rw [view,iv,sub]
    rfl
  · rfl
  · rfl
  · exact updateFlags_frame _ _ _ _ _ permit rfl

theorem andImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (v : Address) (len : Nat)
    (instr : instructionAt i = ⟨.bin .and .q (.reg dst) (.imm v),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := logicUpdate s .q dst (s.regs.get dst &&& v) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr]
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have iv : Value.trunc .q v = v := wide _
    have vres : Value.trunc .q (s.regs.get dst &&& v) = s.regs.get dst &&& v := wide _
    simp [step,Cpu.stopped,start.live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
      Value.writeView,view,iv,vres,logicUpdate,updateFlags,update,pc]
  · rfl
  · rfl
  · exact update_frame s dst _ (sitePC base next) permit

theorem zeroReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.bin .xor .d (.reg dst) (.reg dst),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := logicUpdate s .d dst 0 (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_xor_reg_reg _ _ _ start.live,pc,BitVec.xor_self]
    rfl
  · rfl
  · rfl
  · exact update_frame s dst _ (sitePC base next) permit

def shiftUpdate (s : Cpu) (kind : ShiftKind) (dst : GPR) (value : Address) (n : Nat) (pc : Address) : Cpu :=
  { (updateFlags s dst value (Flags.shiftFlags kind .q (s.regs.get dst) value n
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags) pc) with
    oracle := { s.oracle with cursor := s.oracle.cursor+3 } }

theorem shiftRightImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (count : BitVec 8) (len : Nat)
    (instr : instructionAt i = ⟨.shift .shr .q (.reg dst) (.imm8 count),len⟩)
    (nonzero : Flags.shiftCount .q count ≠ 0)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let n := Flags.shiftCount .q count
    let t := shiftUpdate s .shr dst (s.regs.get dst >>> n) n (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_shift_reg_nonzero _ _ _ _ start.live nonzero,pc]
    dsimp only
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have input : Value.trunc .q (s.regs.get dst) = s.regs.get dst := wide _
    rw [view,input]
    rfl
  · rfl
  · rfl
  · exact update_frame s dst _ (sitePC base next) permit

theorem testReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.bin .test .q (.reg dst) (.reg dst),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) :
    let t := { (advance s (sitePC base next)) with
      flags := Flags.logic .q (s.regs.get dst) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor+1 } }
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_test_reg_reg _ _ _ start.live,pc,BitVec.and_self]
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have input : Value.trunc .q (s.regs.get dst) = s.regs.get dst := wide _
    rw [view,input]
    rfl
  · rfl
  · rfl
  · rfl

theorem decrement {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.un .dec .q (.reg dst),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := updateFlags s dst (s.regs.get dst - 1#64)
      (Flags.dec .q (s.regs.get dst) s.flags) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_dec_reg _ _ start.live,pc]
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have sub : Flags.subResult .q (s.regs.get dst) 1 = s.regs.get dst - 1#64 := wide _
    rw [view,sub]
    rfl
  · rfl
  · rfl
  · exact updateFlags_frame _ _ _ _ _ permit rfl

theorem shiftLeftImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (count : BitVec 8) (len : Nat)
    (instr : instructionAt i = ⟨.shift .shl .q (.reg dst) (.imm8 count),len⟩)
    (nonzero : Flags.shiftCount .q count ≠ 0)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let n := Flags.shiftCount .q count
    let t := shiftUpdate s .shl dst (s.regs.get dst <<< n) n (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_shift_reg_nonzero _ _ _ _ start.live nonzero,pc]
    dsimp only
    have view : s.getReg .q dst = s.regs.get dst := wide _
    have out : Value.trunc .q (s.regs.get dst <<< Flags.shiftCount .q count) =
      s.regs.get dst <<< Flags.shiftCount .q count := wide _
    rw [view,out]
    rfl
  · rfl
  · rfl
  · exact update_frame s dst _ (sitePC base next) permit

theorem orReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst src : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.bin .or .q (.reg dst) (.reg src),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := logicUpdate s .q dst (s.regs.get dst ||| s.regs.get src) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_or_reg_reg _ _ _ start.live,pc]
    have v1 : s.getReg .q dst = s.regs.get dst := wide _
    have v2 : s.getReg .q src = s.regs.get src := wide _
    have out : Value.trunc .q (s.regs.get dst ||| s.regs.get src) = s.regs.get dst ||| s.regs.get src := wide _
    rw [v1,v2,out]
    rfl
  · rfl
  · rfl
  · exact update_frame s dst _ (sitePC base next) permit

theorem shiftRightCl {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.shift .shr .q (.reg dst) .cl,len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let n := Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)
    let value := s.regs.get dst >>> n
    let t := if n = 0 then update s dst value (sitePC base next)
      else shiftUpdate s .shr dst value n (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  intro n value t
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  have view : s.getReg .q dst = s.regs.get dst := wide _
  have input : Value.trunc .q (s.regs.get dst) = s.regs.get dst := wide _
  have matching : retire i s =
      step ⟨.shift .shr .q (.reg dst) (.imm8 ((s.getReg .b .rcx).setWidth 8)),len⟩ s := by
    unfold retire
    rw [instr]
    rfl
  apply readOnly start obs rfl
  · rw [matching]
    by_cases zero : n = 0
    · rw [step_shift_reg_zero _ _ _ _ start.live zero,pc,view,input]
      unfold t value
      rw [if_pos zero,zero]
      rfl
    · rw [step_shift_reg_nonzero _ _ _ _ start.live zero,pc]
      dsimp only
      rw [view,input]
      unfold t
      rw [if_neg zero]
      rfl
  · unfold t
    split <;> rfl
  · unfold t
    split <;> rfl
  · unfold t
    split <;> exact update_frame s dst _ (sitePC base next) permit

theorem subReg {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (dst src : GPR) (len : Nat)
    (instr : instructionAt i = ⟨.bin .sub .q (.reg dst) (.reg src),len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (permit : allowed dst = true) :
    let t := updateFlags s dst (s.regs.get dst - s.regs.get src)
      (Flags.sub .q (s.regs.get dst) (s.regs.get src) s.flags) (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs := observePlain start (len:=len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · unfold retire
    rw [instr,step_sub_reg_reg _ _ _ start.live,pc]
    have v1 : s.getReg .q dst = s.regs.get dst := wide _
    have v2 : s.getReg .q src = s.regs.get src := wide _
    have sub : Flags.subResult .q (s.regs.get dst) (s.regs.get src) = s.regs.get dst - s.regs.get src := wide _
    rw [v1,v2,sub]
    rfl
  · rfl
  · rfl
  · exact updateFlags_frame _ _ _ _ _ permit rfl

private theorem byte_view (s : Cpu) (r : GPR) :
    s.getReg .b r = ((s.regs.get r).truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (s.regs.get r &&& 255#64).toNat = _
  simp only [BitVec.toNat_and,BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth]
  change ((s.regs.get r).toNat &&& (2^8-1)) = ((s.regs.get r).toNat % 2^8) % 2^64
  rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (s.regs.get r).toNat (by decide : 0 < 2^8); omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem storeByte {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (src : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (instr : instructionAt i = ⟨.mov .b (.mem ea) (.reg src),len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (address : ea.addr s (sitePC base next) = addr)
    (loaded : ImageLoaded base (s.mem.writeN addr ((s.regs.get src).truncate 8 |>.zeroExtend 64) 1)) :
    let value := (s.regs.get src).truncate 8 |>.zeroExtend 64
    let t := {(advance s (sitePC base next)) with mem := s.mem.writeN addr value 1}
    Retires base s [writing base offsets[i.val]! len addr 1 value] t ∧ Cursor base next t := by
  intro value t
  let ev := writing base offsets[i.val]! len addr 1 value
  have evaluated : retire i s = t := by
    unfold retire
    rw [instr,step_mov_mem_reg _ _ _ start.live unlocked,pc,address,byte_view]
    rfl
  have obs : observe (instructionAt i) s = ev := by
    rw [instr]
    change Access.mk s.rip len none (some (ea.addr s (s.rip+BitVec.ofNat 64 len),1,value)) = _
    rw [pc,address,start.rip]
    rfl
  have effect : Effect s (retire i s) (sitePC base next) s.regs ev := by
    rw [evaluated]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have result := goto start s.regs ev effect obs loaded
  rwa [evaluated] at result

theorem storeWord {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (src : GPR) (ea : Ea) (len : Nat) (addr : Address)
    (instr : instructionAt i = ⟨.mov .q (.mem ea) (.reg src),len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (address : ea.addr s (sitePC base next) = addr)
    (loaded : ImageLoaded base (s.mem.writeN addr (s.regs.get src) 8)) :
    let value := s.regs.get src
    let t := {(advance s (sitePC base next)) with mem := s.mem.writeN addr value 8}
    Retires base s [writing base offsets[i.val]! len addr 8 value] t ∧ Cursor base next t := by
  intro value t
  let ev := writing base offsets[i.val]! len addr 8 value
  have evaluated : retire i s = t := by
    unfold retire
    rw [instr,step_mov_mem_reg _ _ _ start.live unlocked,pc,address]
    have view : s.getReg .q src = s.regs.get src := BitVec.and_allOnes
    rw [view]
    rfl
  have obs : observe (instructionAt i) s = ev := by
    rw [instr]
    change Access.mk s.rip len none (some (ea.addr s (s.rip+BitVec.ofNat 64 len),8,value)) = _
    rw [pc,address,start.rip]
    rfl
  have effect : Effect s (retire i s) (sitePC base next) s.regs ev := by
    rw [evaluated]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have result := goto start s.regs ev effect obs loaded
  rwa [evaluated] at result

theorem storeWordImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (value : Address) (ea : Ea) (len : Nat) (addr : Address)
    (instr : instructionAt i = ⟨.mov .q (.mem ea) (.imm value),len⟩) (unlocked : ea.lock = false)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) (address : ea.addr s (sitePC base next) = addr)
    (loaded : ImageLoaded base (s.mem.writeN addr value 8)) :
    let t := {(advance s (sitePC base next)) with mem := s.mem.writeN addr value 8}
    Retires base s [writing base offsets[i.val]! len addr 8 value] t ∧ Cursor base next t := by
  intro t
  let ev := writing base offsets[i.val]! len addr 8 value
  have evaluated : retire i s = t := by
    unfold retire
    rw [instr]
    have view : Value.trunc .q value = value := BitVec.and_allOnes
    simp [step,Cpu.stopped,start.live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,Mem.writeSize,unlocked,pc,address,
      view,t,advance]
  have obs : observe (instructionAt i) s = ev := by
    rw [instr]
    change Access.mk s.rip len none (some (ea.addr s (s.rip+BitVec.ofNat 64 len),8,value)) = _
    rw [pc,address,start.rip]
    rfl
  have effect : Effect s (retire i s) (sitePC base next) s.regs ev := by
    rw [evaluated]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have result := goto start s.regs ev effect obs loaded
  rwa [evaluated] at result

def tested (s : Cpu) (r : GPR) (mask ip : Address) : Cpu :=
  { (advance s ip) with
    flags := Flags.logic .d (Value.trunc .d (s.getReg .d r &&& Value.trunc .d mask))
      (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 } }

theorem testImm {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (r : GPR) (mask : Address) (len : Nat)
    (instr : instructionAt i = ⟨.bin .test .d (.reg r) (.imm mask), len⟩)
    (pc : s.rip + BitVec.ofNat 64 len = sitePC base next) :
    let t := tested s r mask (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have obs := observePlain start (len := len) (by rw [instr]; rfl)
  apply readOnly start obs rfl
  · have step_test : X86.step ⟨.bin .test .d (.reg r) (.imm mask), len⟩ s =
        tested s r mask (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, Cpu.stopped, start.live, wellFormed2, Operand.isMem, Cpu.undefBit, Oracle.draw,
        Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, tested, advance]
    unfold retire
    rw [instr, step_test, pc]
  · rfl
  · rfl
  · rfl


end Discv5.ENRTextDecode.X86_64
