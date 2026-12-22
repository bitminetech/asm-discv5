import Proofs.Discv5NodeAddX86_64PeerFetch

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-- Extensional equality accommodates different list representations of memory. -/
def PeerReadEq (m n : Mem) : Prop := ∀ p, m.read p = n.read p

theorem peer_write {m n : Mem} (same : PeerReadEq m n) (p : Val) (v : BitVec 8) :
    PeerReadEq (m.write p v) (n.write p v) := by
  intro q
  by_cases eq : q = p
  · subst q; simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same q

theorem peer_write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    PeerReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q; simp [apart]
  · by_cases right : q = p
    · subst q; simp [apart.symm]
    · simp [left, right]

theorem peer_writeN_commute {m n : Mem} {a : Val} {b : BitVec 8}
    (same : PeerReadEq n (m.write a b)) (p v : Val) (width : Nat)
    (away : ∀ i < width, a ≠ p + BitVec.ofNat 64 i) :
    PeerReadEq (n.writeN p v width) ((m.writeN p v width).write a b) := by
  induction width generalizing m n p v with
  | zero => exact same
  | succ width ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < width) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : PeerReadEq (n.write p w) ((m.write p w).write a b) :=
      fun q => (peer_write same p w q).trans (peer_write_commute m a p b w head q)
    exact ih edge _ _ tail

private theorem peer_store_register {s t : Cpu} {a : Val} {b : BitVec 8} (sz : Size) (ea : Ea) (src : GPR) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (unlocked : ea.lock = false)
    (away : ∀ k < sz.bytes, a ≠ ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k) :
    step ⟨.mov sz (.mem ea) (.reg src),len⟩ t =
      {step ⟨.mov sz (.mem ea) (.reg src),len⟩ s with mem :=
        (step ⟨.mov sz (.mem ea) (.reg src),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.mov sz (.mem ea) (.reg src),len⟩ t).mem
      ((step ⟨.mov sz (.mem ea) (.reg src),len⟩ s).mem.write a b) := by
  have live' : t.ms = none := (congrArg Cpu.ms regs).trans live
  rw [step_mov_mem_reg sz ea src live' unlocked, step_mov_mem_reg sz ea src live unlocked, regs]
  exact ⟨rfl, peer_writeN_commute memory _ _ _ away⟩


private def OtherReads (s : Cpu) (i : Instr) (a : Val) : Prop :=
  ∀ p n, (observe s i).read = some (p, n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ a

private def OtherWrites (s : Cpu) (i : Instr) (a : Val) : Prop :=
  ∀ p n, (observe s i).write = some (p, n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j

def SameReads (s t : Cpu) (i : Instr) : Prop :=
  ∀ p n, (observe s i).read = some (p,n) → ∀ j < n,
    t.mem.read (p + BitVec.ofNat 64 j) = s.mem.read (p + BitVec.ofNat 64 j)

private theorem peer_read {s t : Cpu} {i : Instr} (reads : SameReads s t i) {p : Val} {sz : Size}
    (access : (observe s i).read = some (p, sz.bytes)) :
    t.mem.readSize sz p = s.mem.readSize sz p := by
  exact Discv5.IPLAN.X86_64.readN_eq p sz.bytes (reads p sz.bytes access)

private theorem patch_agrees {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (patch : BytePatch s t a b) (away : OtherReads s i a) : SameReads s t i := by
  intro p n read j fit
  rw [patch.2, Mem.read_write_ne _ _ _ _ (away p n read j fit)]

private theorem clean_peer {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (patch : BytePatch s t a b)
    (replace : step i {s with mem := t.mem} = {step i s with mem := t.mem})
    (sameMem : (step i s).mem = s.mem) :
    BytePatch (step i s) (step i t) a b := by
  have actual : step i t = {step i s with mem := t.mem} := by
    conv => lhs; rw [patch.1]
    exact replace
  rw [actual]
  exact ⟨rfl, by rw [sameMem]; exact patch.2⟩

private theorem replace_ite (p : Prop) [Decidable p] (s t : Cpu) (m : Mem) :
    ({(if p then s else t) with mem := m} : Cpu) =
      if p then {s with mem := m} else {t with mem := m} := by split <;> rfl

private theorem mem_ite (p : Prop) [Decidable p] (s t : Cpu) :
    (if p then s else t).mem = if p then s.mem else t.mem := by split <;> rfl

private theorem peer_mov_load {s t : Cpu} {a : Val} {b : BitVec 8} (patch : BytePatch s t a b)
    (live : s.ms = none) (sz : Size) (dst : GPR) (ea : Ea) (len : Nat)
    (reads : SameReads s t ⟨.mov sz (.reg dst) (.mem ea),len⟩) :
    BytePatch (step ⟨.mov sz (.reg dst) (.mem ea),len⟩ s)
      (step ⟨.mov sz (.reg dst) (.mem ea),len⟩ t) a b := by
  have value := peer_read reads (sz := sz) rfl
  by_cases lock : ea.lock = false
  · have running : ({s with mem := t.mem} : Cpu).ms = none := live
    apply clean_peer patch
    · rw [step_mov_reg_mem sz dst ea running lock, step_mov_reg_mem sz dst ea live lock]
      simp [Cpu.setRip, Cpu.setReg, Cpu.readMem, Ea.addr, Ea.offset, Cpu.segBase] at value ⊢
      rw [value]
    · rw [step_mov_reg_mem sz dst ea live lock]
  · have lock' : ea.lock = true := by cases h : ea.lock <;> simp_all
    apply clean_peer patch
    · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, lock', Cpu.halt]
    · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, lock', Cpu.halt]

private theorem peer_mov_store {s t : Cpu} {a : Val} {b : BitVec 8} (patch : BytePatch s t a b)
    (live : s.ms = none) (sz : Size) (src : GPR) (ea : Ea) (len : Nat)
    (writes : OtherWrites s ⟨.mov sz (.mem ea) (.reg src),len⟩ a) :
    BytePatch (step ⟨.mov sz (.mem ea) (.reg src),len⟩ s)
      (step ⟨.mov sz (.mem ea) (.reg src),len⟩ t) a b := by
  by_cases lock : ea.lock = false
  · exact peer_store_register sz ea src len patch.1 patch.2 live lock (writes _ _ rfl)
  · have lock' : ea.lock = true := by cases h : ea.lock <;> simp_all
    apply clean_peer patch
    · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, lock', Cpu.halt]
    · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, lock', Cpu.halt]

private theorem peer_movx_load {s t : Cpu} {a : Val} {b : BitVec 8} (patch : BytePatch s t a b)
    (live : s.ms = none) (dst : GPR) (ea : Ea) (len : Nat)
    (reads : SameReads s t ⟨.movx .zero .d .b dst (.mem ea),len⟩) :
    BytePatch (step ⟨.movx .zero .d .b dst (.mem ea),len⟩ s)
      (step ⟨.movx .zero .d .b dst (.mem ea),len⟩ t) a b := by
  have value := peer_read reads (sz := .b) rfl
  apply clean_peer patch
  · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, Cpu.readOperand,
      Cpu.setReg, Cpu.readMem, Cpu.setRip, Cpu.halt, Ea.addr, Ea.offset, Cpu.segBase] at value ⊢
    rw [value]
    split <;> rfl
  · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, Cpu.readOperand,
      Cpu.setReg, Cpu.readMem, Cpu.setRip, Cpu.halt]
    split <;> rfl

private theorem peer_binary_load {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (kind : BinKind) (sz : Size)
    (reg : GPR) (ea : Ea) (len : Nat)
    (reads : SameReads s t ⟨.bin kind sz (.reg reg) (.mem ea),len⟩) :
    BytePatch (step ⟨.bin kind sz (.reg reg) (.mem ea),len⟩ s)
      (step ⟨.bin kind sz (.reg reg) (.mem ea),len⟩ t) a b := by
  have access : (observe s ⟨.bin kind sz (.reg reg) (.mem ea),len⟩).read =
      some (ea.addr s (s.rip + BitVec.ofNat 64 len), sz.bytes) := by cases kind <;> rfl
  have value := peer_read reads (sz := sz) access
  apply clean_peer patch
  · simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable,
      Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Bool.false_and, Bool.false_or, Bool.not_false,
      Ea.addr, Ea.offset, Cpu.segBase] at value ⊢
    rw [value]
    cases kind <;> simp [live, replace_ite]
    all_goals repeat' first | rfl | split
  · cases kind <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable,
      Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem]
    all_goals repeat' first | rfl | split

private theorem peer_compare_load {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (sz : Size)
    (ea : Ea) (src : Operand) (len : Nat) (source : match src with | .reg _ | .imm _ => True | _ => False)
    (reads : SameReads s t ⟨.bin .cmp sz (.mem ea) src,len⟩) :
    BytePatch (step ⟨.bin .cmp sz (.mem ea) src,len⟩ s)
      (step ⟨.bin .cmp sz (.mem ea) src,len⟩ t) a b := by
  have access : (observe s ⟨.bin .cmp sz (.mem ea) src,len⟩).read =
      some (ea.addr s (s.rip + BitVec.ofNat 64 len), sz.bytes) := rfl
  have value := peer_read reads (sz := sz) access
  cases src <;> try contradiction
  all_goals apply clean_peer patch
  all_goals simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable,
      Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Bool.false_and, Bool.false_or, Bool.not_false,
      Ea.addr, Ea.offset, Cpu.segBase] at value ⊢
  all_goals try rw [value]
  all_goals simp [live, replace_ite, mem_ite]
  all_goals repeat' first | rfl | split

private theorem peer_return {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (len : Nat)
    (reads : SameReads s t ⟨.ret,len⟩) :
    BytePatch (step ⟨.ret,len⟩ s) (step ⟨.ret,len⟩ t) a b := by
  have value := peer_read reads (sz := .q) rfl
  apply clean_peer patch
  · simp only [step, Cpu.stopped, live, Option.isSome_none, if_false, Cpu.halt, Regs.get,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.readMem, Cpu.setReg,
      List.any_nil, Bool.false_and]
    rw [value]
    simp [live, replace_ite]
  · simp only [step, Cpu.stopped, live, Option.isSome_none, if_false, Cpu.halt, Regs.get,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.readMem, Cpu.setReg,
      List.any_nil, Bool.false_and]
    simp [mem_ite]

private theorem peer_push {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (reg : GPR) (len : Nat)
    (writes : OtherWrites s ⟨.push .q (.reg reg),len⟩ a) :
    BytePatch (step ⟨.push .q (.reg reg),len⟩ s) (step ⟨.push .q (.reg reg),len⟩ t) a b := by
  have live' : t.ms = none := by rw [patch.1]; exact live
  rw [step_push_reg .q reg live', step_push_reg .q reg live, patch.1]
  exact ⟨rfl, peer_writeN_commute patch.2 _ _ _ (writes _ _ rfl)⟩

private theorem peer_pop {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (reg : GPR) (len : Nat)
    (reads : SameReads s t ⟨.pop .q (.reg reg),len⟩) :
    BytePatch (step ⟨.pop .q (.reg reg),len⟩ s) (step ⟨.pop .q (.reg reg),len⟩ t) a b := by
  have value := peer_read reads (sz := .q) rfl
  apply clean_peer patch
  · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable,
      Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.popValue, Cpu.readMem, Cpu.writeOperand, Regs.get, value]
  · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable,
      Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.popValue, Cpu.readMem, Cpu.writeOperand, Regs.get]

private theorem peer_call {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (d : Val) (len : Nat)
    (writes : OtherWrites s ⟨.call (.rel d),len⟩ a) :
    BytePatch (step ⟨.call (.rel d),len⟩ s) (step ⟨.call (.rel d),len⟩ t) a b := by
  have live' : t.ms = none := by rw [patch.1]; exact live
  by_cases canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + d) = true
  · have canon' : canonical (t.rip + BitVec.ofNat 64 len + d) = true := by rw [patch.1]; exact canonicalTarget
    rw [step_call_rel d live' canon', step_call_rel d live canonicalTarget, patch.1]
    exact ⟨rfl, peer_writeN_commute patch.2 _ _ _ (writes _ _ rfl)⟩
  · apply clean_peer patch
    · simp [step, Cpu.stopped, live, Op.lockIllegal, canonicalTarget, Cpu.halt]
    · simp [step, Cpu.stopped, live, Op.lockIllegal, canonicalTarget, Cpu.halt]

private theorem peer_immediate_store {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (sz : Size) (ea : Ea) (immediate : Val) (len : Nat)
    (writes : OtherWrites s ⟨.mov sz (.mem ea) (.imm immediate),len⟩ a) :
    BytePatch (step ⟨.mov sz (.mem ea) (.imm immediate),len⟩ s)
      (step ⟨.mov sz (.mem ea) (.imm immediate),len⟩ t) a b := by
  have away := writes _ _ (show (observe s ⟨.mov sz (.mem ea) (.imm immediate),len⟩).write =
    some (ea.addr s (s.rip + BitVec.ofNat 64 len), sz.bytes) from rfl)
  by_cases locked : ea.lock = true
  · apply clean_peer patch
    · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, locked, Cpu.halt]
    · simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, locked, Cpu.halt]
  · rw [patch.1]
    simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, locked,
      Cpu.halt, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem, Cpu.writeMem, BytePatch]
    exact peer_writeN_commute patch.2 _ _ _ away

private theorem peer_increment {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (ea : Ea) (len : Nat)
    (reads : SameReads s t ⟨.un .inc .q (.mem ea),len⟩)
    (writes : OtherWrites s ⟨.un .inc .q (.mem ea),len⟩ a) :
    BytePatch (step ⟨.un .inc .q (.mem ea),len⟩ s) (step ⟨.un .inc .q (.mem ea),len⟩ t) a b := by
  have access : (observe s ⟨.un .inc .q (.mem ea),len⟩).read =
      some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8) := rfl
  have value := peer_read reads (sz := .q) access
  have writes : ∀ j < 8, a ≠ ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 j :=
    writes _ _ rfl
  rw [patch.1]
  simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable, Cpu.halt,
    Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.segBase] at value ⊢
  rw [value]
  refine ⟨rfl, ?_⟩
  exact peer_writeN_commute patch.2 _ _ _ writes

private theorem peer_copy {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (clear : s.flags.df = false)
    (reads : SameReads s t Discv5.Copy.X86_64.copyBytes)
    (writes : OtherWrites s Discv5.Copy.X86_64.copyBytes a) :
    BytePatch (step Discv5.Copy.X86_64.copyBytes s) (step Discv5.Copy.X86_64.copyBytes t) a b := by
  have running : ({s with mem := t.mem} : Cpu).ms = none := live
  rw [patch.1]
  by_cases zero : s.regs.rcx = 0#64
  · rw [Discv5.Copy.X86_64.iterationExit _ live zero, Discv5.Copy.X86_64.iterationExit _ running zero]
    exact ⟨rfl, patch.2⟩
  · have read : (observe s Discv5.Copy.X86_64.copyBytes).read = some (s.regs.rsi, 1) := by
      simp [observe, Discv5.Copy.X86_64.copyBytes, zero]
    have write : (observe s Discv5.Copy.X86_64.copyBytes).write = some (s.regs.rdi, 1) := by
      simp [observe, Discv5.Copy.X86_64.copyBytes, zero]
    have dest : a ≠ s.regs.rdi := by simpa using writes _ _ write 0 (by omega)
    have sameByte : t.mem.read s.regs.rsi = s.mem.read s.regs.rsi := by
      simpa using reads _ _ read 0 (by omega)
    rw [Discv5.Copy.X86_64.iteration _ live clear zero, Discv5.Copy.X86_64.iteration _ running clear zero]
    refine ⟨rfl, ?_⟩
    change PeerReadEq (t.mem.write s.regs.rdi (t.mem.read s.regs.rsi))
      ((s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)).write a b)
    rw [sameByte]
    exact fun p => (peer_write patch.2 _ _ p).trans (peer_write_commute _ _ _ _ _ dest p)

private theorem native_stos_iteration (s : Cpu) (live : s.ms = none) (clear : s.flags.df = false)
    (positive : s.regs.rcx ≠ 0#64) :
    step Discv5.Zero.X86_64.zeroBytes s =
      {s with
        regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + 1}
        mem := s.mem.write s.regs.rdi (s.regs.rax.setWidth 8 &&& 255#8)} := by
  have appliesStore : repApplies .rep .stos = true := by decide
  simp [Discv5.Zero.X86_64.zeroBytes, step, Cpu.stopped, live, Op.lockIllegal, appliesStore,
    RepPrefix.terminates, Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes, Mem.writeSize, Mem.writeN,
    clear, positive]

private theorem peer_zero {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) (clear : s.flags.df = false)
    (writes : OtherWrites s Discv5.Zero.X86_64.zeroBytes a) :
    BytePatch (step Discv5.Zero.X86_64.zeroBytes s) (step Discv5.Zero.X86_64.zeroBytes t) a b := by
  have running : ({s with mem := t.mem} : Cpu).ms = none := live
  rw [patch.1]
  by_cases zero : s.regs.rcx = 0#64
  · rw [Discv5.Zero.X86_64.iterationExit _ live zero, Discv5.Zero.X86_64.iterationExit _ running zero]
    exact ⟨rfl, patch.2⟩
  · have write : (observe s Discv5.Zero.X86_64.zeroBytes).write = some (s.regs.rdi, 1) := by
      simp [observe, Discv5.Zero.X86_64.zeroBytes, zero]
    have dest : a ≠ s.regs.rdi := by simpa using writes _ _ write 0 (by omega)
    rw [native_stos_iteration _ live clear zero, native_stos_iteration _ running clear zero]
    refine ⟨rfl, ?_⟩
    change PeerReadEq (t.mem.write s.regs.rdi (s.regs.rax.setWidth 8 &&& 255#8))
      ((s.mem.write s.regs.rdi (s.regs.rax.setWidth 8 &&& 255#8)).write a b)
    exact fun p => (peer_write patch.2 _ _ p).trans (peer_write_commute _ _ _ _ _ dest p)

private theorem ordinary_step_peer {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (patch : BytePatch s t a b) (live : s.ms = none)
    (ordinary : platformOrdinary i.op = true) (supported : accessSupported i.op = true)
    (reads : SameReads s t i) (writes : OtherWrites s i a) :
    BytePatch (step i s) (step i t) a b := by
  cases i with
  | mk op len =>
    cases op <;> simp only [platformOrdinary, Bool.false_eq_true] at ordinary
    case push sz src =>
      cases src <;> simp [accessSupported, lowRegister] at supported
      rename_i reg high
      cases high <;> simp [lowRegister] at supported
      subst sz
      exact peer_push patch live reg len writes
    case pop sz dst =>
      cases dst <;> simp [accessSupported, lowRegister] at supported
      rename_i reg high
      cases high <;> simp [lowRegister] at supported
      subst sz
      exact peer_pop patch live reg len reads
    case call target =>
      cases target <;> simp [accessSupported] at supported
      exact peer_call patch live _ len writes
    case ret =>
      exact peer_return patch live len reads
    case mov sz dst src =>
      cases dst <;> cases src
      all_goals repeat first | cases ‹Bool›
      all_goals simp [accessSupported, lowRegister, registerOrImmediate, moveAccess, Operand.isMem] at supported
      case reg.mem.false =>
        exact peer_mov_load patch live sz _ _ len reads
      case mem.reg.false =>
        exact peer_mov_store patch live sz _ _ len writes
      case mem.imm =>
        exact peer_immediate_store patch live sz _ _ len writes
      all_goals apply clean_peer patch
      all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, wellFormed2, Operand.isMem]
    case movx kind dstSize srcSize dst src =>
      cases src <;> simp [accessSupported, Operand.isMem] at supported
      obtain ⟨rfl, rfl, rfl⟩ := supported
      exact peer_movx_load patch live dst _ len reads
    case bin kind sz dst src =>
      cases dst <;> cases src
      all_goals repeat first | cases ‹Bool›
      all_goals simp [accessSupported, lowRegister, registerOrImmediate, binaryAccess, Operand.isMem] at supported
      case reg.mem.false =>
        exact peer_binary_load patch live kind sz _ _ len reads
      case mem.reg.false =>
        subst kind
        exact peer_compare_load patch live sz _ _ len trivial reads
      case mem.imm =>
        subst kind
        exact peer_compare_load patch live sz _ _ len trivial reads
      all_goals cases kind
      all_goals apply clean_peer patch
      all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
        Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, wellFormed2, Operand.isMem, replace_ite, mem_ite]
    case un kind sz dst =>
      cases dst
      all_goals repeat first | cases ‹Bool›
      all_goals simp [accessSupported, lowRegister, Operand.isMem] at supported
      case mem =>
        obtain ⟨rfl, rfl⟩ := supported
        exact peer_increment patch live _ len reads writes
      all_goals cases kind
      all_goals apply clean_peer patch
      all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
        Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, wellFormed2, Operand.isMem]
    case jmp target =>
      cases target <;> simp [accessSupported] at supported
      apply clean_peer patch
      all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
        replace_ite, mem_ite]
    all_goals repeat first | cases ‹Operand› | cases ‹Bool›
    all_goals simp [accessSupported, lowRegister] at supported
    all_goals apply clean_peer patch
    all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Operand.locked, Op.lockable,
      Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.setReg, Cpu.getReg, Cpu.readOperand,
      Cpu.writeOperand, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, replace_ite, mem_ite]
    all_goals repeat' first | rfl | split

private theorem peer_bitscan {s t : Cpu} {a : Val} {b : BitVec 8}
    (patch : BytePatch s t a b) (live : s.ms = none) :
    BytePatch (step ⟨.bitcnt .bsr .q .rdx (.reg .rdx),4⟩ s)
      (step ⟨.bitcnt .bsr .q .rdx (.reg .rdx),4⟩ t) a b := by
  apply clean_peer patch
  all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
    Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2, Operand.isMem, Operand.locked,
    bitScanStep, replace_ite, mem_ite]
  all_goals repeat' first | rfl | split

private theorem native_step_peer_agreed {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (patch : BytePatch s t a b) (live : s.ms = none) (clear : s.flags.df = false)
    (supported : platformSupported i = true)
    (reads : SameReads s t i) (writes : OtherWrites s i a) :
    BytePatch (step i s) (step i t) a b := by
  simp only [platformSupported, Bool.or_eq_true, decide_eq_true_eq] at supported
  rcases supported with (((ordinary | copy) | zero) | scan)
  · simp only [Bool.and_eq_true] at ordinary
    exact ordinary_step_peer patch live ordinary.1 ordinary.2 reads writes
  · subst i; exact peer_copy patch live clear reads writes
  · subst i; exact peer_zero patch live clear writes
  · subst i; exact peer_bitscan patch live

theorem native_step_peer {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (patch : BytePatch s t a b) (live : s.ms = none) (clear : s.flags.df = false)
    (supported : platformSupported i = true)
    (reads : OtherReads s i a) (writes : OtherWrites s i a) :
    BytePatch (step i s) (step i t) a b :=
  native_step_peer_agreed patch live clear supported (patch_agrees patch reads) writes

private theorem self_patch (s : Cpu) (a : Val) : BytePatch s s a (s.mem.read a) := by
  refine ⟨rfl, ?_⟩
  intro p
  by_cases hit : p = a
  · subst p; simp
  · exact (Mem.read_write_ne _ _ _ _ hit).symm

theorem ordinary_step_write_frame {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (ordinary : platformOrdinary i.op = true)
    (supported : accessSupported i.op = true)
    (writes : ∀ p n, (observe s i).write = some (p,n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    (step i s).mem.read a = s.mem.read a := by
  have final := ordinary_step_peer (self_patch s a) live ordinary supported (fun _ _ _ _ _ => rfl) writes
  simpa using final.2 a

theorem native_step_write_frame {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (clear : s.flags.df = false) (supported : platformSupported i = true)
    (writes : ∀ p n, (observe s i).write = some (p,n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    (step i s).mem.read a = s.mem.read a := by
  have final := native_step_peer_agreed (self_patch s a) live clear supported (fun _ _ _ _ _ => rfl) writes
  simpa using final.2 a

theorem Replay.write_frame {base stop : Val} {s t : Cpu} {events : List Access} {a : Val}
    (execution : Replay base stop s events t) (clear : s.flags.df = false)
    (writes : ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    t.mem.read a = s.mem.read a := by
  induction execution with
  | done => rfl
  | @next current final instr tail live inside fetched rest ih =>
    have supported := linked_fetch_supported base current instr fetched
    have nextClear : (step instr current).flags.df = false :=
      (congrArg (fun x => x.2.2.1) (supported_platform current instr supported live clear)).trans clear
    have one := native_step_write_frame live clear supported (writes _ (List.mem_cons_self))
    have rest := ih nextClear (fun e h => writes e (List.mem_cons_of_mem _ h))
    exact rest.trans one

theorem native_prefix_write_frame {g : Grants} {s t : Cpu} {events : List Access}
    (entry : Entry g s enr) (execution : Replay s.rip (continuation s) s events t)
    {a : Val} (outside : ∀ region ∈ writeRegions s, ¬region.Contains a) :
    t.mem.read a = s.mem.read a := by
  apply execution.write_frame entry.directionClear
  intro e member p n write j fit eq
  obtain ⟨region, member, inside, _⟩ := (native_prefix_granted entry execution e member).2.2 p n write j fit
  exact outside region member (eq.symm ▸ inside)

theorem observe_memory (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  cases i with
  | mk op len =>
    cases op
    all_goals try rfl
    all_goals repeat first | cases ‹Operand› | cases ‹BinKind› | cases ‹MovxKind› | cases ‹Size› | cases ‹RepPrefix› | cases ‹StringOp› | cases ‹JmpTarget› | cases ‹Bool›
    all_goals first | rfl | (simp [observe, Ea.addr, Ea.offset, Cpu.segBase])


theorem Replay.peer {g : Grants} {initial s t patched : Cpu} {events : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) s events t)
    (clear : s.flags.df = false) {a : Val} {b : BitVec 8} (outside : PeerOutside initial a)
    (patch : BytePatch s patched a b)
    (grants : ∀ event ∈ events, ByteGranted g initial event) :
    ∃ final, Replay initial.rip (continuation initial) patched events final ∧ BytePatch t final a b := by
  induction path generalizing patched with
  | done =>
    exact ⟨patched, .done _, patch⟩
  | @next current final instr tail live inside fetched rest ih =>
    have classified := linked_fetch_supported initial.rip current instr fetched
    have disjoint := byte_granted_peer_disjoint (grants _ (List.mem_cons_self)) outside
    have stepPatch := native_step_peer patch live clear classified disjoint.2.1
      (fun p n hits j fits => (disjoint.2.2 p n hits j fits).symm)
    have nextClear : (step instr current).flags.df = false := by
      exact (congrArg (fun x => x.2.2.1) (supported_platform current instr classified live clear)).trans clear
    have nextGrants : ∀ event ∈ tail, ByteGranted g initial event :=
      fun event member => grants event (List.mem_cons_of_mem _ member)
    obtain ⟨patchedFinal, replay, same⟩ := ih nextClear stepPatch nextGrants
    have patchedLive : patched.ms = none := by rw [patch.1]; exact live
    have patchedInside : patched.rip ≠ continuation initial := by rw [patch.1]; exact inside
    have patchedFetch := (linked_fetch_peer entry outside patch).trans fetched
    have sameObserve : observe patched instr = observe current instr := by
      conv => lhs; rw [patch.1]
      exact observe_memory current _ instr
    exact ⟨patchedFinal, sameObserve ▸ .next patchedLive patchedInside patchedFetch replay, same⟩

theorem native_peer_suffix {g : Grants} {initial s t : Cpu} {pre post : List Access}
    (entry : Entry g initial enr)
    (before : Replay initial.rip (continuation initial) initial pre s)
    (after : Replay initial.rip (continuation initial) s post t)
    {a : Val} (outside : PeerOutside initial a) (b : BitVec 8) :
    ∃ final, Replay initial.rip (continuation initial) {s with mem := s.mem.write a b} post final ∧
      BytePatch t final a b := by
  have clear : s.flags.df = false :=
    (congrArg (fun x => x.2.2.1) (before.platform entry.directionClear)).trans entry.directionClear
  refine after.peer entry clear outside ⟨rfl,fun _ => rfl⟩ ?_
  intro e h
  exact native_prefix_granted entry (before.append after) e (List.mem_append_right _ h)

end Discv5.NodeAdd.X86_64
