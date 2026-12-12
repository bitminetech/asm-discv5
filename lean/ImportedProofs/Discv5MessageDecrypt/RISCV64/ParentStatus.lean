import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentGuardRun

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)

def testCode : Instruction := ⟨.addi 17 0 3, 2⟩

def testCodeSite (linked : LinkedImage) : Site :=
  (sites linked)[44]'(by cases linked <;> decide +kernel)

theorem testCode_checked (linked : LinkedImage) : ScalarGuardSite linked (testCodeSite linked) 124 testCode := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def testStatus : Instruction := ⟨.branch .ne 10 17 6, 4⟩

def testStatusSite (linked : LinkedImage) : Site :=
  (sites linked)[45]'(by cases linked <;> decide +kernel)

theorem testStatus_checked (linked : LinkedImage) : ScalarGuardSite linked (testStatusSite linked) 126 testStatus := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def rejectStatus : Instruction := ⟨.addi 10 0 7, 2⟩

def rejectStatusSite (linked : LinkedImage) : Site :=
  (sites linked)[46]'(by cases linked <;> decide +kernel)

theorem rejectStatus_checked (linked : LinkedImage) : ScalarGuardSite linked (rejectStatusSite linked) 130 rejectStatus := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def translateNative (s : CPU) : CPU :=
  let tested := testStatus.step (testCode.step s)
  if s.reg 10#5 = 3#64 then rejectStatus.step tested else tested

theorem translate_native_fields (s : CPU) :
    (translateNative s).pc = s.pc + 8#64 ∧
    (translateNative s).reg 10#5 = (if s.reg 10#5 = 3#64 then 7#64 else s.reg 10#5) ∧
    (translateNative s).mem = s.mem ∧ (translateNative s).reg 2#5 = s.reg 2#5 := by
  by_cases equal : s.reg 10#5 = 3#64 <;>
    simp [translateNative, testStatus, testCode, rejectStatus, Instruction.step, Branch.taken,
      reg_put, show s.reg 0#5 = 0#64 from rfl, equal, BitVec.add_assoc] ; simp [CPU.reg, CPU.put, CPU.advance]

theorem translate_native_path {linked : LinkedImage} {s : CPU}
    (pc : s.pc = wrappedAddress linked + 124#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) extent = true) :
    GuardPath linked s
      (testCodeSite linked :: testStatusSite linked :: (if s.reg 10#5 = 3#64 then [rejectStatusSite linked] else []))
      (translateNative s) := by
  have start := (testCode_checked linked).path pc loaded executable
  have next : (testCode.step s).pc = wrappedAddress linked + 126#64 := by
    simp [testCode, Instruction.step, pc, BitVec.add_assoc]
  have test := (testStatus_checked linked).path next loaded executable
  refine .scalar start (.scalar test ?_)
  unfold translateNative
  split
  next bad =>
    have step : testStatus.step (testCode.step s) = (testCode.step s).advance 4 := by
      simp [testStatus, testCode, Instruction.step, Branch.taken, reg_put,
        show s.reg 0#5 = 0#64 from rfl, bad]
    have this : (testStatus.step (testCode.step s)).pc = wrappedAddress linked + 130#64 := by
      simp [step, next, BitVec.add_assoc]
    have mem : (testStatus.step (testCode.step s)).mem = s.mem := by rw [step]; rfl
    exact .scalar ((rejectStatus_checked linked).path this (mem ▸ loaded) (mem ▸ executable)) (.done _)
  next _ => exact .done _

theorem translate_native_platform (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (translateNative s).reg r = s.reg r := by
  rcases h with rfl | rfl <;> (unfold translateNative; split <;>
    simp [testStatus, testCode, rejectStatus, Instruction.step, CPU.reg, CPU.put, CPU.advance] <;> split <;> simp)

#print axioms translate_native_path
end Discv5.MessageDecrypt.RISCV64
