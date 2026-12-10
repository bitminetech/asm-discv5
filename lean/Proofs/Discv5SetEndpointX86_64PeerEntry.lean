import Proofs.Discv5SetEndpointX86_64PeerInstructions

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

inductive EntryPeerInstruction : Instr → Prop where
  | plain {i : Instr} (p : Discv5.IPLAN.X86_64.ReadOnly i)
      (reads : ∀ s, (Discv5.IPLAN.X86_64.observe s i).read = (Discv5.EntrySet.X86_64.observe s i).read) : EntryPeerInstruction i
  | push (r : GPR) (n : Nat) : EntryPeerInstruction ⟨.push .q (.reg r), n⟩
  | pop (r : GPR) (n : Nat) (notSP : GPR.rsp ≠ r) : EntryPeerInstruction ⟨.pop .q (.reg r), n⟩
  | call (d : Val) (n : Nat) : EntryPeerInstruction ⟨.call (.rel d), n⟩
  | storeQ (ea : Ea) (src : GPR) (n : Nat) (unlocked : ea.lock = false) :
      EntryPeerInstruction ⟨.mov .q (.mem ea) (.reg src), n⟩
  | storeB (ea : Ea) (src : GPR) (n : Nat) (unlocked : ea.lock = false) :
      EntryPeerInstruction ⟨.mov .b (.mem ea) (.reg src), n⟩
  | cmpRM (r : GPR) (ea : Ea) (n : Nat) : EntryPeerInstruction ⟨.bin .cmp .q (.reg r) (.mem ea), n⟩
  | cmpMR (ea : Ea) (r : GPR) (n : Nat) : EntryPeerInstruction ⟨.bin .cmp .q (.mem ea) (.reg r), n⟩
  | imulReg (dst src : GPR) (v : Val) (n : Nat) : EntryPeerInstruction ⟨.imulr .q dst (.reg src) (some v), n⟩
  | imulMem (dst : GPR) (ea : Ea) (v : Val) (n : Nat) : EntryPeerInstruction ⟨.imulr .q dst (.mem ea) (some v), n⟩
  | unaryReg (op : UnKind) (r : GPR) (n : Nat) : EntryPeerInstruction ⟨.un op .q (.reg r), n⟩
  | incMem (ea : Ea) (n : Nat) (unlocked : ea.lock = false) : EntryPeerInstruction ⟨.un .inc .q (.mem ea), n⟩
  | decMem (ea : Ea) (n : Nat) (unlocked : ea.lock = false) : EntryPeerInstruction ⟨.un .dec .q (.mem ea), n⟩

set_option maxRecDepth 8192 in
theorem entry_instructions_peer {i : Instr} (listed : i ∈ Discv5.EntrySet.X86_64.instructions) : EntryPeerInstruction i := by
  simp only [Discv5.EntrySet.X86_64.instructions, Discv5.EntrySet.X86_64.encodings, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .push _ _ | exact .pop _ _ (by decide) | exact .call _ _ | exact .storeQ _ _ _ rfl | exact .storeB _ _ _ rfl | exact .cmpRM _ _ _ | exact .cmpMR _ _ _ | exact .imulReg _ _ _ _ | exact .imulMem _ _ _ _ | exact .unaryReg _ _ _ | exact .incMem _ _ rfl | exact .decMem _ _ rfl | exact .plain (by constructor) (fun _ => rfl)

theorem peer_unary_reg {s t : Cpu} {a : Val} {b : BitVec 8} (op : UnKind) (r : GPR) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b)) :
    step ⟨.un op .q (.reg r),len⟩ t =
      {step ⟨.un op .q (.reg r),len⟩ s with mem := (step ⟨.un op .q (.reg r),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.un op .q (.reg r),len⟩ t).mem
      ((step ⟨.un op .q (.reg r),len⟩ s).mem.write a b) := by
  rw [regs]
  simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false]
  repeat' first | exact ⟨rfl, memory⟩ | split

theorem peer_imul_reg {s t : Cpu} {a : Val} {b : BitVec 8} (dst src : GPR) (v : Val) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b)) :
    step ⟨.imulr .q dst (.reg src) (some v),len⟩ t =
      {step ⟨.imulr .q dst (.reg src) (some v),len⟩ s with mem := (step ⟨.imulr .q dst (.reg src) (some v),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.imulr .q dst (.reg src) (some v),len⟩ t).mem
      ((step ⟨.imulr .q dst (.reg src) (some v),len⟩ s).mem.write a b) := by
  rw [regs]
  simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false]
  repeat' first | exact ⟨rfl, memory⟩ | split

theorem peer_cmp_reg_mem {s t : Cpu} {a : Val} {b : BitVec 8} (r : GPR) (ea : Ea) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ k < 8, ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k ≠ a) :
    step ⟨.bin .cmp .q (.reg r) (.mem ea),len⟩ t =
      {step ⟨.bin .cmp .q (.reg r) (.mem ea),len⟩ s with mem := (step ⟨.bin .cmp .q (.reg r) (.mem ea),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.bin .cmp .q (.reg r) (.mem ea),len⟩ t).mem
      ((step ⟨.bin .cmp .q (.reg r) (.mem ea),len⟩ s).mem.write a b) := by
  have value : t.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) =
      s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) := by
    apply Discv5.IPLAN.X86_64.readN_eq
    intro k fit
    rw [memory, Mem.read_write_ne _ _ _ _ (away k fit)]
  rw [regs]
  simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
  simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
  rw [value]
  repeat' first | exact ⟨rfl, memory⟩ | split

theorem peer_imul_mem {s t : Cpu} {a : Val} {b : BitVec 8} (r : GPR) (ea : Ea) (v : Val) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ k < 8, ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k ≠ a) :
    step ⟨.imulr .q r (.mem ea) (some v),len⟩ t =
      {step ⟨.imulr .q r (.mem ea) (some v),len⟩ s with mem := (step ⟨.imulr .q r (.mem ea) (some v),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.imulr .q r (.mem ea) (some v),len⟩ t).mem
      ((step ⟨.imulr .q r (.mem ea) (some v),len⟩ s).mem.write a b) := by
  have value : t.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) =
      s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) := by
    apply Discv5.IPLAN.X86_64.readN_eq
    intro k fit
    rw [memory, Mem.read_write_ne _ _ _ _ (away k fit)]
  rw [regs]
  simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
  simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
  rw [value]
  repeat' first | exact ⟨rfl, memory⟩ | split

theorem peer_cmp_mem_reg {s t : Cpu} {a : Val} {b : BitVec 8} (r : GPR) (ea : Ea) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ k < 8, ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k ≠ a) :
    step ⟨.bin .cmp .q (.mem ea) (.reg r),len⟩ t =
      {step ⟨.bin .cmp .q (.mem ea) (.reg r),len⟩ s with mem := (step ⟨.bin .cmp .q (.mem ea) (.reg r),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.bin .cmp .q (.mem ea) (.reg r),len⟩ t).mem
      ((step ⟨.bin .cmp .q (.mem ea) (.reg r),len⟩ s).mem.write a b) := by
  have value : t.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) =
      s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) := by
    apply Discv5.IPLAN.X86_64.readN_eq
    intro k fit
    rw [memory, Mem.read_write_ne _ _ _ _ (away k fit)]
  rw [regs]
  simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
  simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
  rw [value]
  repeat' first | exact ⟨rfl, memory⟩ | split

theorem peer_inc_mem {s t : Cpu} {a : Val} {b : BitVec 8} (ea : Ea) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (unlocked : ea.lock = false)
    (away : ∀ k < 8, ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k ≠ a) :
    step ⟨.un .inc .q (.mem ea),len⟩ t =
      {step ⟨.un .inc .q (.mem ea),len⟩ s with mem := (step ⟨.un .inc .q (.mem ea),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.un .inc .q (.mem ea),len⟩ t).mem
      ((step ⟨.un .inc .q (.mem ea),len⟩ s).mem.write a b) := by
  have value : t.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) =
      s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) := by
    apply Discv5.IPLAN.X86_64.readN_eq
    intro k fit
    rw [memory, Mem.read_write_ne _ _ _ _ (away k fit)]
  rw [regs]
  simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false, unlocked]
  simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
  simp only [Ea.addr, Ea.offset, Cpu.segBase]
  rw [value]
  constructor
  · rfl
  · apply peer_writeN_commute memory
    intro k fit eq
    apply away k fit
    exact eq.symm

theorem peer_dec_mem {s t : Cpu} {a : Val} {b : BitVec 8} (ea : Ea) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (unlocked : ea.lock = false)
    (away : ∀ k < 8, ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k ≠ a) :
    step ⟨.un .dec .q (.mem ea),len⟩ t =
      {step ⟨.un .dec .q (.mem ea),len⟩ s with mem := (step ⟨.un .dec .q (.mem ea),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.un .dec .q (.mem ea),len⟩ t).mem
      ((step ⟨.un .dec .q (.mem ea),len⟩ s).mem.write a b) := by
  have value : t.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) =
      s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) := by
    apply Discv5.IPLAN.X86_64.readN_eq
    intro k fit
    rw [memory, Mem.read_write_ne _ _ _ _ (away k fit)]
  rw [regs]
  simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false, unlocked]
  simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
  simp only [Ea.addr, Ea.offset, Cpu.segBase]
  rw [value]
  constructor
  · rfl
  · apply peer_writeN_commute memory
    intro k fit eq
    apply away k fit
    exact eq.symm

theorem peer_entry_step {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (allowed : EntryPeerInstruction i)
    (noRead : ∀ p n, (Discv5.EntrySet.X86_64.observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
    (noWrite : ∀ p n, (Discv5.EntrySet.X86_64.observe s i).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k)
    :
    step i t = {step i s with mem := (step i t).mem} ∧
      PeerReadEq (step i t).mem ((step i s).mem.write a b) := by
  cases allowed with
  | plain ordinary reads =>
    apply peer_readOnly_step regs memory ordinary
    intro p n observed k fit
    rw [reads] at observed
    exact noRead p n observed k fit
  | push r n => exact peer_push r n regs memory live (noWrite _ _ rfl)
  | pop r n notSP => exact peer_pop r n regs memory live notSP (noRead _ _ rfl)
  | call d n => exact peer_call d n regs memory live (noWrite _ _ rfl)
  | storeQ ea src n unlocked => exact peer_store .q ea src n regs memory live unlocked (noWrite _ _ rfl)
  | storeB ea src n unlocked => exact peer_store .b ea src n regs memory live unlocked (noWrite _ _ rfl)
  | cmpRM r ea n => exact peer_cmp_reg_mem r ea n regs memory (noRead _ _ rfl)
  | cmpMR ea r n => exact peer_cmp_mem_reg r ea n regs memory (noRead _ _ rfl)
  | imulReg dst src v n => exact peer_imul_reg dst src v n regs memory
  | imulMem dst ea v n => exact peer_imul_mem dst ea v n regs memory (noRead _ _ rfl)
  | unaryReg op r n => exact peer_unary_reg op r n regs memory
  | incMem ea n unlocked => exact peer_inc_mem ea n regs memory live unlocked (noRead _ _ rfl)
  | decMem ea n unlocked => exact peer_dec_mem ea n regs memory live unlocked (noRead _ _ rfl)

end Discv5.SetEndpoint.X86_64
