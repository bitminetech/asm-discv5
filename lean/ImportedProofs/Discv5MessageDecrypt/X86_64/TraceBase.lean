import ImportedProofs.Discv5MessageDecrypt.X86_64.WrapperReplay

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.AES128CTR.X86_64 (ctrAccesses)

def linearTrace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (ctrAccesses s i).getD []) :: linearTrace rest (step i s)

@[simp] theorem linearTrace_length (code : List Instr) (s : Cpu) : (linearTrace code s).length = code.length := by
  induction code generalizing s <;> simp [linearTrace, *]

theorem WrapperPath.trace {base : Val} {wc wg : UInt32} {a : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (ran : WrapperPath base wc wg a s code events t) :
    events = linearTrace code s := by
  induction ran with
  | nil => rfl
  | cons head tail ih =>
    unfold linearTrace
    rw [show ctrAccesses _ _ = _ from head.observed, ih]
    rfl

def traceRows (base : Val) (rows : List (Nat × Instr × List DataAccess)) : List Event :=
  rows.map fun (pc, i, access) => (base + BitVec.ofNat 64 pc, i, access)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

def prepareCopyTrace (pc sp packet : Val) : List Event :=
  traceRows pc [
    (0, putWord .rsp 16 (.reg .r15) 5, [⟨true, sp + 16#64, 8⟩]),
    (5, putWord .rsp 0 (.imm 1304) 8, [⟨true, sp, 8⟩]),
    (13, putWord .rsp 8 (.imm 24) 9, [⟨true, sp + 8#64, 8⟩]),
    (22, loadWord .rsi .r12 8 5, [⟨false, packet + 8#64, 8⟩]),
    (27, add .rsi .r12, []), (30, add .rsi .r14, []),
    (33, pointer .rdi .rsp 24 5, []), (38, move .rdx .r15, [])]

theorem prepare_copy_trace (s : Cpu) (live : s.ms = none) :
    linearTrace prepareCopy s = prepareCopyTrace s.rip s.regs.rsp s.regs.r12 := by
  simp only [linearTrace, prepareCopy, step_putRegister, step_putImmediate, step_loadWord, step_addWord,
    step_pointer, step_move, live, prepareCopyTrace, traceRows, List.map_cons, List.map_nil]
  simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, putWord, loadWord, add, pointer, move,
    operandAccess, adr, Ea.addr, Ea.offset, dataAccesses, Size.bytes, Regs.get, Regs.set, BitVec.add_assoc]

def prepareOpenTrace (pc : Val) : List Event :=
  traceRows pc [(0, move .rdi .rbp, []), (3, pointer .rsi .rbx 16 4, []),
    (7, move .rdx .rsp, []), (10, pointer .rcx .rbx 528 7, []), (17, move .r8 .r13, [])]

theorem prepare_open_trace (s : Cpu) (live : s.ms = none) :
    linearTrace prepareOpen s = prepareOpenTrace s.rip := by
  simp only [linearTrace, prepareOpen, step_move, step_pointer, live, prepareOpenTrace, traceRows,
    List.map_cons, List.map_nil]
  simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, operandAccess, dataAccesses, move,
    pointer, BitVec.add_assoc]

def restoreTrace (pc sp : Val) : List Event :=
  traceRows pc [(0, release, []),
    (7, restoreReg .r15 2, [⟨false, sp + 1320#64, 8⟩]),
    (9, restoreReg .r14 2, [⟨false, sp + 1328#64, 8⟩]),
    (11, restoreReg .r13 2, [⟨false, sp + 1336#64, 8⟩]),
    (13, restoreReg .r12 2, [⟨false, sp + 1344#64, 8⟩]),
    (15, restoreReg .rbp 1, [⟨false, sp + 1352#64, 8⟩]),
    (16, restoreReg .rbx 1, [⟨false, sp + 1360#64, 8⟩]),
    (17, returnInst, [⟨false, sp + 1368#64, 8⟩])]

theorem restore_trace (s : Cpu) (live : s.ms = none) :
    linearTrace (restore ++ [returnInst]) s = restoreTrace s.rip s.regs.rsp := by
  have n15 : GPR.rsp ≠ .r15 := by decide
  have n14 : GPR.rsp ≠ .r14 := by decide
  have n13 : GPR.rsp ≠ .r13 := by decide
  have n12 : GPR.rsp ≠ .r12 := by decide
  have nbp : GPR.rsp ≠ .rbp := by decide
  have nbx : GPR.rsp ≠ .rbx := by decide
  have p15 (k : Cpu) (run : k.ms = none) := step_restore k run .r15 2 n15
  have p14 (k : Cpu) (run : k.ms = none) := step_restore k run .r14 2 n14
  have p13 (k : Cpu) (run : k.ms = none) := step_restore k run .r13 2 n13
  have p12 (k : Cpu) (run : k.ms = none) := step_restore k run .r12 2 n12
  have pbp (k : Cpu) (run : k.ms = none) := step_restore k run .rbp 1 nbp
  have pbx (k : Cpu) (run : k.ms = none) := step_restore k run .rbx 1 nbx
  simp only [restore, List.cons_append, List.nil_append, linearTrace, step_release, p15, p14,
    p13, p12, pbp, pbx, live, restoreTrace, traceRows, List.map_cons, List.map_nil]
  simp [release, restoreReg, returnInst, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses, operandAccess, Regs.get, Regs.set, BitVec.add_assoc, Size.bytes]

end Discv5.MessageDecrypt.X86_64
