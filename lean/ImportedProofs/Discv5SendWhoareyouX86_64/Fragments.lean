import ImportedProofs.Discv5SendWhoareyouX86_64.Image
import ImportedProofs.Discv5ReseedX86_64.Restore
import ImportedProofs.Discv5ReseedX86_64.TraceSpec

namespace Discv5.SendWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Reseed.X86_64 (adr save move restoreReg ret save_step move_step pop_step ret_step)
open Discv5.Reseed.X86_64 (wrapperAccesses)

set_option maxRecDepth 16384

private def stackMove (op : BinKind) : Instr := ⟨.bin op .q (.reg .rsp) (.imm 8), 4⟩
private def address (dst src : GPR) (n : Val) (width : Nat) : Instr :=
  ⟨.lea .q dst (adr src n), width⟩
private def storeImm (dst : GPR) (off value : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem (adr dst off)) (.imm value), width⟩
private def count (value : Val) : Instr := ⟨.mov .d (.reg .rdx) (.imm value), 5⟩

inductive Fragment
  | header | mask | iv | masked | send | leave
  deriving DecidableEq

def Fragment.sites : Fragment → List Nat
  | .header => offsets.take 20
  | .mask => [99, 102, 106, 109]
  | .iv => [117, 124, 132, 140, 148, 152, 156]
  | .masked => [166, 169, 174]
  | .send => [184, 187]
  | .leave => offsets.drop 41

def Fragment.instructions : Fragment → List Instr
  | .header =>
    [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
     stackMove .sub, move .r15 .rdi, move .rbx .rsi,
     address .rbp .r15 11016 7, address .r12 .rbp 80 4,
     storeImm .rbp 16 47 8, storeImm .rbp 0 72 8, storeImm .rbp 8 24 8,
     storeImm .r12 16 0 9, storeImm .r12 0 72 8, storeImm .r12 8 24 9,
     address .rdi .rbp 24 4, address .rsi .rbx 88 4, count 47]
  | .mask => [move .rdi .rbx, address .rsi .rbx 72 4, move .rdx .rbp, move .rcx .r12]
  | .iv =>
    [address .r13 .r15 6776 7, storeImm .r13 16 63 8,
     storeImm .r13 0 1304 8, storeImm .r13 8 24 8,
     address .rdi .r13 24 4, address .rsi .rbx 72 4, count 16]
  | .masked => [move .rdi .rax, address .rsi .r12 24 5, count 47]
  | .send => [move .rdi .r15, address .rsi .rbx 32 4]
  | .leave =>
    [stackMove .add, restoreReg .r15 2, restoreReg .r14 2, restoreReg .r13 2, restoreReg .r12 2,
      restoreReg .rbp 1, restoreReg .rbx 1, ret]

theorem Fragment.decoded (fragment : Fragment) :
    fragment.sites.map (decode archiveTemplate) = fragment.instructions.map some := by
  cases fragment <;> decide +kernel

def Fragment.run (fragment : Fragment) (s : Cpu) : Cpu :=
  fragment.instructions.foldl (fun cpu instr => X86.step instr cpu) s

attribute [local irreducible] Mem.readSize Mem.writeSize

private theorem stack_sub_step (s : Cpu) (live : s.ms = none) :
    X86.step (stackMove .sub) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := s.rip + 4#64
      flags := Flags.sub .q (s.regs.get .rsp) 8#64 s.flags} := by
  simp [stackMove, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

private theorem stack_add_step (s : Cpu) (live : s.ms = none) :
    X86.step (stackMove .add) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
      rip := s.rip + 4#64
      flags := Flags.add .q (s.regs.get .rsp) 8#64 s.flags} := by
  simp [stackMove, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult]

private theorem address_step (s : Cpu) (live : s.ms = none) (dst src : GPR) (n : Val) (width : Nat) :
    X86.step (address dst src n width) s = {s with
      regs := s.regs.set dst (s.regs.get src + n), rip := s.rip + BitVec.ofNat 64 width} := by
  simp [address, X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, adr, Ea.offset, Value.writeView]

private theorem store_step (s : Cpu) (live : s.ms = none) (dst : GPR) (off value : Val) (width : Nat) :
    X86.step (storeImm dst off value width) s = {s with
      mem := s.mem.writeSize .q (s.regs.get dst + off) value, rip := s.rip + BitVec.ofNat 64 width} := by
  simp [storeImm, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

private theorem count_step (s : Cpu) (live : s.ms = none) (value : Val) :
    X86.step (count value) s = {s with
      regs := s.regs.set .rdx (Value.trunc .d value), rip := s.rip + 5#64} := by
  simp [count, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem header_arguments (s : Cpu) (live : s.ms = none) :
    let next := Fragment.header.run s
    let temporary := s.regs.get .rdi + 11016#64
    next.ms = none ∧ next.rip = s.rip + 94#64 ∧ next.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      next.regs.get .r15 = s.regs.get .rdi ∧ next.regs.get .rbx = s.regs.get .rsi ∧
      next.regs.get .rbp = temporary ∧ next.regs.get .r12 = temporary + 80#64 ∧
      next.regs.get .rdi = temporary + 24#64 ∧ next.regs.get .rsi = s.regs.get .rsi + 88#64 ∧
      next.regs.get .rdx = 47#64 := by
  simp [Fragment.run, Fragment.instructions, save_step, stack_sub_step, move_step, address_step, store_step,
    count_step, live, BitVec.add_assoc, BitVec.sub_eq_add_neg, Regs.get_set_ne]
  rfl

theorem mask_arguments (s : Cpu) (live : s.ms = none) :
    let next := Fragment.mask.run s
    next.ms = none ∧ next.rip = s.rip + 13#64 ∧ next.mem = s.mem ∧ next.regs.get .rsp = s.regs.get .rsp ∧
      next.regs.get .rdi = s.regs.get .rbx ∧ next.regs.get .rsi = s.regs.get .rbx + 72#64 ∧
      next.regs.get .rdx = s.regs.get .rbp ∧ next.regs.get .rcx = s.regs.get .r12 := by
  simp [Fragment.run, Fragment.instructions, move_step, address_step, live, BitVec.add_assoc, Regs.get_set_ne]

theorem iv_arguments (s : Cpu) (live : s.ms = none) :
    let next := Fragment.iv.run s
    let packet := s.regs.get .r15 + 6776#64
    next.ms = none ∧ next.rip = s.rip + 44#64 ∧ next.regs.get .rsp = s.regs.get .rsp ∧
      next.regs.get .r13 = packet ∧ next.regs.get .rdi = packet + 24#64 ∧
      next.regs.get .rsi = s.regs.get .rbx + 72#64 ∧ next.regs.get .rdx = 16#64 := by
  simp [Fragment.run, Fragment.instructions, address_step, store_step, count_step, live,
    BitVec.add_assoc, Regs.get_set_ne]
  rfl

theorem masked_arguments (s : Cpu) (live : s.ms = none) :
    let next := Fragment.masked.run s
    next.ms = none ∧ next.rip = s.rip + 13#64 ∧ next.mem = s.mem ∧ next.regs.get .rsp = s.regs.get .rsp ∧
      next.regs.get .rdi = s.regs.get .rax ∧ next.regs.get .rsi = s.regs.get .r12 + 24#64 ∧
      next.regs.get .rdx = 47#64 := by
  simp [Fragment.run, Fragment.instructions, move_step, address_step, count_step, live, BitVec.add_assoc, Regs.get_set_ne]
  rfl

theorem send_arguments (s : Cpu) (live : s.ms = none) :
    let next := Fragment.send.run s
    next.ms = none ∧ next.rip = s.rip + 7#64 ∧ next.mem = s.mem ∧ next.regs.get .rsp = s.regs.get .rsp ∧
      next.regs.get .rdi = s.regs.get .r15 ∧ next.regs.get .rsi = s.regs.get .rbx + 32#64 := by
  simp [Fragment.run, Fragment.instructions, move_step, address_step, live, BitVec.add_assoc, Regs.get_set_ne]

theorem middle_preserves (fragment : Fragment) (s : Cpu) (live : s.ms = none)
    (internal : fragment = .mask ∨ fragment = .iv ∨ fragment = .masked ∨ fragment = .send) :
    let next := fragment.run s
    next.regs.get .rsp = s.regs.get .rsp ∧ next.regs.get .r15 = s.regs.get .r15 ∧ next.regs.get .rbx = s.regs.get .rbx ∧
      next.regs.get .rbp = s.regs.get .rbp ∧ next.regs.get .r12 = s.regs.get .r12 := by
  rcases internal with rfl | rfl | rfl | rfl
  all_goals
    simp [Fragment.run, Fragment.instructions, List.foldl_cons, List.foldl_nil, move_step, address_step,
      store_step, count_step, live, Regs.get_set_ne]

theorem middle_df (fragment : Fragment) (s : Cpu) (live : s.ms = none)
    (internal : fragment = .mask ∨ fragment = .iv ∨ fragment = .masked ∨ fragment = .send) :
    (fragment.run s).flags.df = s.flags.df := by
  rcases internal with rfl | rfl | rfl | rfl
  all_goals
    simp only [Fragment.run, Fragment.instructions, List.foldl_cons, List.foldl_nil, move_step, address_step,
      store_step, count_step, live]

theorem header_df (s : Cpu) (live : s.ms = none) :
    (Fragment.header.run s).flags.df = s.flags.df := by
  simp only [Fragment.run, Fragment.instructions, List.foldl_cons, List.foldl_nil, save_step, stack_sub_step,
    move_step, address_step, store_step, count_step, live]
  rfl

def savedMemory (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let m := s.mem.writeSize .q (sp - 8#64) (s.regs.get .rbx)
  let m := m.writeSize .q (sp - 16#64) (s.regs.get .rbp)
  let m := m.writeSize .q (sp - 24#64) (s.regs.get .r12)
  let m := m.writeSize .q (sp - 32#64) (s.regs.get .r13)
  let m := m.writeSize .q (sp - 40#64) (s.regs.get .r14)
  m.writeSize .q (sp - 48#64) (s.regs.get .r15)

def maskMetadata (s : Cpu) : Mem :=
  let temp := s.regs.get .rdi + 11016#64
  let m := (savedMemory s).writeSize .q (temp + 16#64) 47#64
  let m := m.writeSize .q temp 72#64
  let m := m.writeSize .q (temp + 8#64) 24#64
  let m := m.writeSize .q (temp + 96#64) 0#64
  let m := m.writeSize .q (temp + 80#64) 72#64
  m.writeSize .q (temp + 88#64) 24#64

theorem header_memory (s : Cpu) (live : s.ms = none) :
    (Fragment.header.run s).mem = maskMetadata s := by
  simp [Fragment.run, Fragment.instructions, save_step, stack_sub_step, move_step,
    address_step, store_step, count_step, live, maskMetadata, savedMemory,
    BitVec.add_assoc, BitVec.sub_eq_add_neg, Regs.get_set_ne]

def packetMetadata (s : Cpu) : Mem :=
  let packet := s.regs.get .r15 + 6776#64
  let m := s.mem.writeSize .q (packet + 16#64) 63#64
  let m := m.writeSize .q packet 1304#64
  m.writeSize .q (packet + 8#64) 24#64

theorem iv_memory (s : Cpu) (live : s.ms = none) :
    (Fragment.iv.run s).mem = packetMetadata s := by
  simp [Fragment.run, Fragment.instructions, address_step, store_step, count_step, live,
    packetMetadata, BitVec.add_assoc, Regs.get_set_ne]

theorem leave_registers (s : Cpu) (live : s.ms = none)
    (valid : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true) :
    let out := Fragment.leave.run s
    out.ms = none ∧ out.mem = s.mem ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp + 56#64) ∧
      out.regs.get .rsp = s.regs.get .rsp + 64#64 ∧
      out.regs.get .rbx = s.mem.readSize .q (s.regs.get .rsp + 48#64) ∧
      out.regs.get .rbp = s.mem.readSize .q (s.regs.get .rsp + 40#64) ∧
      out.regs.get .r12 = s.mem.readSize .q (s.regs.get .rsp + 32#64) ∧
      out.regs.get .r13 = s.mem.readSize .q (s.regs.get .rsp + 24#64) ∧
      out.regs.get .r14 = s.mem.readSize .q (s.regs.get .rsp + 16#64) ∧
      out.regs.get .r15 = s.mem.readSize .q (s.regs.get .rsp + 8#64) := by
  simp [Fragment.run, Fragment.instructions, stack_add_step, pop_step, ret_step, live,
    Regs.get_set_ne, BitVec.add_assoc, valid]

/-- The ordered architectural data accesses of a straight-line caller fragment. -/
def operandTrace : List Instr → Cpu → List DataAccess
  | [], _ => []
  | instruction :: rest, state =>
      (wrapperAccesses instruction state).getD [] ++ operandTrace rest (X86.step instruction state)

theorem header_operands (s : Cpu) (live : s.ms = none) :
    operandTrace Fragment.header.instructions s =
      let sp := s.regs.rsp
      let ctx := s.regs.rdi
      [⟨true, sp - 8#64, 8⟩, ⟨true, sp - 16#64, 8⟩, ⟨true, sp - 24#64, 8⟩,
        ⟨true, sp - 32#64, 8⟩, ⟨true, sp - 40#64, 8⟩, ⟨true, sp - 48#64, 8⟩,
        ⟨true, ctx + 11032#64, 8⟩, ⟨true, ctx + 11016#64, 8⟩,
        ⟨true, ctx + 11024#64, 8⟩, ⟨true, ctx + 11112#64, 8⟩,
        ⟨true, ctx + 11096#64, 8⟩, ⟨true, ctx + 11104#64, 8⟩] := by
  simp only [operandTrace, Fragment.instructions, save_step, stack_sub_step, move_step, address_step,
    store_step, live]
  simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    adr, save, move, stackMove, address, storeImm, count, Size.bytes, BitVec.add_assoc,
    BitVec.sub_eq_add_neg, Regs.get_set_ne]
  exact ⟨rfl, rfl⟩

theorem mask_operands (s : Cpu) : operandTrace Fragment.mask.instructions s = [] := rfl

theorem iv_operands (s : Cpu) (live : s.ms = none) :
    operandTrace Fragment.iv.instructions s =
      [⟨true, s.regs.r15 + 6792#64, 8⟩, ⟨true, s.regs.r15 + 6776#64, 8⟩,
        ⟨true, s.regs.r15 + 6784#64, 8⟩] := by
  simp only [operandTrace, Fragment.instructions, address_step, store_step, live]
  simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    adr, address, storeImm, count, Size.bytes, BitVec.add_assoc]
  all_goals rfl

theorem masked_operands (s : Cpu) : operandTrace Fragment.masked.instructions s = [] := rfl

theorem send_operands (s : Cpu) : operandTrace Fragment.send.instructions s = [] := rfl

theorem leave_operands (s : Cpu) (live : s.ms = none) :
    operandTrace Fragment.leave.instructions s =
      let sp := s.regs.rsp
      [⟨false, sp + 8#64, 8⟩, ⟨false, sp + 16#64, 8⟩, ⟨false, sp + 24#64, 8⟩,
        ⟨false, sp + 32#64, 8⟩, ⟨false, sp + 40#64, 8⟩, ⟨false, sp + 48#64, 8⟩,
        ⟨false, sp + 56#64, 8⟩] := by
  simp (disch := first | assumption | decide) only [operandTrace, Fragment.instructions, stack_add_step, pop_step]
  simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, restoreReg, ret, stackMove,
    Regs.get_set_ne, BitVec.add_assoc]
  rfl

def scalarEvents : List Instr → Cpu → List Event
  | [], _ => []
  | op :: rest, s =>
    (s.rip, op, (Discv5.Reseed.X86_64.wrapperAccesses op s).getD []) :: scalarEvents rest (X86.step op s)

theorem Fragment.events_public (fragment : Fragment) (s t : Cpu)
    (left : s.ms = none) (right : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.rsp = t.regs.rsp)
    (context : fragment = .header → s.regs.rdi = t.regs.rdi)
    (saved : fragment = .iv → s.regs.r15 = t.regs.r15) :
    scalarEvents fragment.instructions s = scalarEvents fragment.instructions t := by
  cases fragment
  · have ctx := context rfl
    simp only [scalarEvents, Fragment.instructions, save_step, stack_sub_step, move_step,
      address_step, store_step, left, right]
    simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
      adr, save, move, stackMove, address, storeImm, count, Size.bytes, BitVec.add_assoc,
      BitVec.sub_eq_add_neg, Regs.get_set_ne, pc]
    exact ⟨stack, ctx⟩
  · simp only [scalarEvents, Fragment.instructions, move_step, address_step, left, right]
    simp [pc, wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      move, address]
  · have ctx := saved rfl
    simp only [scalarEvents, Fragment.instructions, address_step, store_step, left, right]
    simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
      adr, address, storeImm, count, Size.bytes, BitVec.add_assoc, pc]
    exact ctx
  · simp only [scalarEvents, Fragment.instructions, move_step, address_step, left, right]
    simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, move, address, count, pc]
  · simp only [scalarEvents, Fragment.instructions, move_step, left, right]
    simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, move, address, pc]
  · simp (disch := first | assumption | decide) only [scalarEvents, Fragment.instructions, stack_add_step, pop_step]
    simp [wrapperAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, restoreReg, ret, stackMove,
      Regs.get_set_ne, BitVec.add_assoc, pc]
    exact stack

inductive ScalarPlan (base : Val) : List (Nat × Instr) → Cpu → List Event → Prop where
  | nil (s : Cpu) : ScalarPlan base [] s []
  | next {off : Nat} {op : Instr} {sites : List (Nat × Instr)} {s : Cpu}
      {accesses : List DataAccess} {tail : List Event}
      (pc : s.rip = base + BitVec.ofNat 64 off)
      (live : s.ms = none) (observed : wrapperAccesses op s = some accesses)
      (later : ScalarPlan base sites (X86.step op s) tail) :
      ScalarPlan base ((off, op) :: sites) s ((s.rip, op, accesses) :: tail)

private theorem plan_cons {base : Val} {off : Nat} {op : Instr}
    {sites : List (Nat × Instr)} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (live : s.ms = none) (observed : (wrapperAccesses op s).isSome = true)
    (rest : ∃ events, ScalarPlan base sites (X86.step op s) events) :
    ∃ events, ScalarPlan base ((off, op) :: sites) s events := by
  obtain ⟨events, planned⟩ := rest
  cases trace : wrapperAccesses op s with
  | none => simp only [trace, Option.isSome_none, Bool.false_eq_true] at observed
  | some accesses => exact ⟨(s.rip, op, accesses) :: events, .next pc live trace planned⟩

private inductive Shape : Instr → Prop
  | push (r : GPR) (width : Nat) : Shape (save r width)
  | move (dst src : GPR) : Shape (move dst src)
  | subStack : Shape (stackMove .sub)
  | addStack : Shape (stackMove .add)
  | lea (dst src : GPR) (offset : Val) (width : Nat) : Shape (address dst src offset width)
  | store (dst : GPR) (offset value : Val) (width : Nat) : Shape (storeImm dst offset value width)
  | imm (value : Val) : Shape (count value)
  | pop (r : GPR) (width : Nat) (valid : r ≠ .rsp) : Shape (restoreReg r width)
  | returnInstruction : Shape ret

private theorem Shape.observed {op : Instr} (shape : Shape op) (s : Cpu) :
    (wrapperAccesses op s).isSome = true := by
  cases shape <;> rfl

private theorem Shape.linear {op : Instr} (shape : Shape op) (s : Cpu) (live : s.ms = none)
    (notRet : op ≠ ret) :
    (X86.step op s).ms = none ∧ (X86.step op s).rip = s.rip + BitVec.ofNat 64 op.len := by
  cases shape
  · rw [save_step _ live]
    exact ⟨live, rfl⟩
  · rw [move_step _ live]
    exact ⟨live, rfl⟩
  · rw [stack_sub_step _ live]
    exact ⟨live, rfl⟩
  · rw [stack_add_step _ live]
    exact ⟨live, rfl⟩
  · rw [address_step _ live]
    exact ⟨live, rfl⟩
  · rw [store_step _ live]
    exact ⟨live, rfl⟩
  · rw [count_step _ live]
    exact ⟨live, rfl⟩
  · rename_i valid
    rw [pop_step _ live _ valid]
    exact ⟨live, rfl⟩
  · exact (notRet rfl).elim

private theorem Fragment.shapes (fragment : Fragment) (op : Instr)
    (member : op ∈ fragment.instructions) : Shape op := by
  cases fragment <;> simp only [Fragment.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  case' send => rcases member with rfl | rfl
  case' header => rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' mask => rcases member with rfl | rfl | rfl | rfl
  case' iv => rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' masked => rcases member with rfl | rfl | rfl
  case' leave => rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact Shape.subStack | exact Shape.addStack | exact Shape.returnInstruction
    | exact Shape.push _ _ | exact Shape.move _ _ | exact Shape.lea _ _ _ _
    | exact Shape.store _ _ _ _ | exact Shape.imm _ | exact Shape.pop _ _ (by decide)

private def contiguous : List (Nat × Instr) → Bool
  | p :: q :: rest => p.2 != ret && p.1 + p.2.len == q.1 && contiguous (q :: rest)
  | _ => true

private theorem plans {base : Val} {s : Cpu} {pairs : List (Nat × Instr)}
    (atPC : ∀ pair, pairs.head? = some pair → s.rip = base + BitVec.ofNat 64 pair.1)
    (live : s.ms = none) (classified : ∀ pair ∈ pairs, Shape pair.2)
    (layout : contiguous pairs = true) :
    ∃ events, ScalarPlan base pairs s events := by
  induction pairs generalizing s with
  | nil => exact ⟨[], .nil _⟩
  | cons pair rest ih =>
    obtain ⟨offset, op⟩ := pair
    have pc := atPC (offset, op) rfl
    have shape := classified (offset, op) List.mem_cons_self
    apply plan_cons pc live (shape.observed s)
    cases rest with
    | nil => exact ⟨[], .nil _⟩
    | cons next tail =>
      have adjacent : ((op != ret) && (offset + op.len == next.1) && contiguous (next :: tail)) = true := layout
      obtain ⟨before, laterLayout⟩ := Bool.and_eq_true_iff.mp adjacent
      obtain ⟨notRetTest, lengthTest⟩ := Bool.and_eq_true_iff.mp before
      have notRet : op ≠ ret := by
        intro equal
        rw [equal] at notRetTest
        change false = true at notRetTest
        cases notRetTest
      have fit := beq_iff_eq.mp lengthTest
      obtain ⟨still, nextPc⟩ := shape.linear s live notRet
      apply ih _ still (fun p h => classified p (.tail _ h)) laterLayout
      intro p head
      have same : next = p := Option.some.inj head
      subst p
      rw [nextPc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, fit]

theorem Fragment.scalar_plan (fragment : Fragment) (base : Val) (s : Cpu)
    (atPC : s.rip = base + BitVec.ofNat 64 fragment.sites.head!)
    (live : s.ms = none) :
    ∃ events, ScalarPlan base (fragment.sites.zip fragment.instructions) s events := by
  apply plans _ live _ (by cases fragment <;> decide +kernel)
  · intro pair selected
    have same : pair.1 = fragment.sites.head! := by
      cases fragment <;> exact congrArg Prod.fst (Option.some.inj selected).symm
    rw [same, atPC]
  · intro pair member
    exact fragment.shapes pair.2 (List.of_mem_zip member).2

def PlatformEffects (s out : Cpu) : Prop :=
  out.flags.df = s.flags.df ∧ out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧ out.oracle.bits = s.oracle.bits

theorem PlatformEffects.chain {s mid out : Cpu} (left : PlatformEffects s mid)
    (right : PlatformEffects mid out) : PlatformEffects s out :=
  ⟨right.1.trans left.1, right.2.1.trans left.2.1,
    right.2.2.1.trans left.2.2.1, right.2.2.2.trans left.2.2.2⟩

set_option linter.unusedSimpArgs false in
theorem Fragment.platform (part : Fragment) (s : Cpu) (live : s.ms = none)
    (destination : part = .leave → canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true) :
    PlatformEffects s (part.run s) := by
  cases part with
  | leave =>
    have can := destination rfl
    simp [PlatformEffects, Fragment.run, Fragment.instructions, stack_add_step, pop_step, ret_step, live,
      Regs.get_set_ne, BitVec.add_assoc, can, Flags.add, Flags.fromResult]
  | header =>
    simp [PlatformEffects, Fragment.run, Fragment.instructions, save_step, stack_sub_step, move_step, address_step,
      count_step, store_step, live, Flags.sub, Flags.fromResult, Regs.get_set_ne, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  | mask | iv | masked | send =>
    simp [PlatformEffects, Fragment.run, Fragment.instructions, move_step, address_step, count_step, store_step, live]

end Discv5.SendWhoareyou.X86_64
