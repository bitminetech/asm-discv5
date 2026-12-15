import Proofs.Discv5ShellReceiveMacOSX86Fetch
import X86.Theorems

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def testRet (s : Cpu) (width : Size) (reg : GPR) (length : Nat) : Cpu :=
  {s with
    rip := s.rip + BitVec.ofNat 64 length
    flags := Flags.logic width (Value.trunc width (s.regs.get reg)) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}}

theorem test_retired (s : Cpu) (width : Size) (reg : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.bin .test width (.reg reg) (.reg reg), length⟩ s = testRet s width reg length := by
  rw [step_test_reg_reg width reg reg live]
  simp only [testRet, Cpu.getReg, Bool.false_eq_true, if_false, Value.trunc,
    BitVec.and_assoc, BitVec.and_self]

def errorBit (s : Cpu) : Bool := (s.regs.rax).getLsbD 31
def zeroResponse (s : Cpu) : Bool := Value.isZero .d s.regs.rax

theorem result_sign (s : Cpu) : Cc.s.eval (testRet s .d .rax 2).flags = errorBit s := by
  simp [testRet, errorBit, Regs.get, Cc.eval, Flags.logic, Flags.fromResult, Value.msb,
    Value.trunc, Size.mask, BitVec.getLsbD_and]
  change (s.regs.rax.getLsbD 31 && (4294967295#64).getLsbD 31) = _
  rw [show (4294967295#64).getLsbD 31 = true by decide +kernel, Bool.and_true]
  rfl

theorem result_zero (s : Cpu) : Cc.e.eval (testRet s .d .rax 2).flags = zeroResponse s := by
  simp [testRet, zeroResponse, Regs.get, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc, BitVec.and_assoc]

def singlePollInstructions : List Instr :=
  [⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩, ⟨.jcc .s 131, 6⟩, ⟨.jcc .e 133, 6⟩]

theorem single_poll_decode : ((linkedSites.drop 143).take 3).map Prod.snd = singlePollInstructions := by
  decide +kernel

def singlePollTarget (s : Cpu) : Val :=
  if errorBit s then s.rip + 139
  else if zeroResponse s then s.rip + 147
  else s.rip + 14

def singlePollDispatch (s : Cpu) : Cpu :=
  let tested := step singlePollInstructions[0]! s
  let errorBranch := step singlePollInstructions[1]! tested
  if errorBit s then errorBranch else step singlePollInstructions[2]! errorBranch

theorem single_poll_dispatch (s : Cpu) (live : s.ms = none)
    (errorLanding : canonical (s.rip + 139) = true)
    (idleLanding : canonical (s.rip + 147) = true) :
    singlePollDispatch s = (testRet s .d .rax 2).setRip (singlePollTarget s) := by
  have instr0 : singlePollInstructions[0]! = ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  have instr1 : singlePollInstructions[1]! = ⟨.jcc .s 131, 6⟩ := rfl
  have instr2 : singlePollInstructions[2]! = ⟨.jcc .e 133, 6⟩ := rfl
  unfold singlePollDispatch singlePollTarget
  rw [instr0, instr1, instr2, test_retired _ _ _ _ live]
  dsimp only
  rw [step_jcc (s := testRet s .d .rax 2) (len := 6) .s 131 live (by
    intro _
    change canonical (s.rip + 2 + 6 + 131) = true
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact errorLanding), result_sign]
  cases err : errorBit s
  · simp only [Bool.false_eq_true, if_false]
    have second : canonical (s.rip + 2 + 6 + 6 + 133) = true := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact idleLanding
    change step ⟨.jcc .e 133, 6⟩ ((testRet s .d .rax 2).setRip (s.rip + 2 + 6)) = _
    rw [step_jcc (s := (testRet s .d .rax 2).setRip (s.rip + 2 + 6)) (len := 6)
      .e 133 live (fun _ => second)]
    change (testRet s .d .rax 2).setRip (if Cc.e.eval (testRet s .d .rax 2).flags then _ else _) = _
    rw [result_zero]
    cases zeroResponse s <;> simp only [Bool.false_eq_true, if_false, if_true, testRet, Cpu.setRip,
      BitVec.add_assoc, BitVec.reduceAdd] <;> rfl
  · simp only [if_true, testRet, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]
    rfl

/-- Poll stores the entire socket revents word. The caller deliberately gives the
socket priority over an already activated deadline. -/
def pairSocketReady (s : Cpu) : Bool := !(Value.isZero .d s.regs.r14)

def pairDispatchInstructions : List Instr :=
  [⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩, ⟨.jcc .ne 82, 2⟩]

theorem pair_dispatch_decode :
    ((linkedSites.drop 126).take 2).map Prod.snd = pairDispatchInstructions := by
  decide +kernel

theorem pair_dispatch (s : Cpu) (live : s.ms = none)
    (landing : canonical (s.rip + 87) = true) :
    step pairDispatchInstructions[1]! (step pairDispatchInstructions[0]! s) =
      (testRet s .d .r14 3).setRip
        (if pairSocketReady s then s.rip + 87 else s.rip + 5) := by
  change step ⟨.jcc .ne 82, 2⟩ (step ⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩ s) = _
  rw [test_retired _ _ _ _ live]
  rw [step_jcc (s := testRet s .d .r14 3) (len := 2) .ne 82 live (by
    intro _
    change canonical (s.rip + 3 + 2 + 82) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using landing)]
  have cond : Cc.ne.eval (testRet s .d .r14 3).flags = pairSocketReady s := by
    simp [testRet, pairSocketReady, Regs.get, Cc.eval, Flags.logic, Flags.fromResult,
      Value.isZero, Value.trunc, BitVec.and_assoc]
  rw [cond]
  cases pairSocketReady s <;>
    simp only [Bool.false_eq_true, if_false, if_true, testRet, Cpu.setRip,
      BitVec.add_assoc, BitVec.reduceAdd] <;> rfl

def pairPollInstructions : List Instr :=
  [⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩, ⟨.jcc .s 194, 6⟩]

theorem pair_poll_decode :
    ((linkedSites.drop 69).take 2).map Prod.snd = pairPollInstructions := by
  decide +kernel

private theorem signed_result_dispatch (s : Cpu) (live : s.ms = none)
    (length : Nat) (displacement : Val)
    (landing : canonical (s.rip + 2 + BitVec.ofNat 64 length + displacement) = true) :
    step ⟨.jcc .s displacement, length⟩ (step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s) =
      (testRet s .d .rax 2).setRip
        (if errorBit s then s.rip + 2 + BitVec.ofNat 64 length + displacement
         else s.rip + 2 + BitVec.ofNat 64 length) := by
  rw [test_retired _ _ _ _ live]
  rw [step_jcc (s := testRet s .d .rax 2) (len := length) .s displacement live (fun _ => landing), result_sign]
  rfl

theorem pair_poll_result (s : Cpu) (live : s.ms = none)
    (landing : canonical (s.rip + 202) = true) :
    step pairPollInstructions[1]! (step pairPollInstructions[0]! s) =
      (testRet s .d .rax 2).setRip
        (if errorBit s then s.rip + 202 else s.rip + 8) := by
  change step ⟨.jcc .s 194, 6⟩ (step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s) = _
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    signed_result_dispatch s live 6 194 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using landing)

def selectResultInstructions : List Instr :=
  [⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩, ⟨.jcc .s 34, 2⟩]

theorem select_result_decode :
    ((linkedSites.drop 103).take 2).map Prod.snd = selectResultInstructions := by
  decide +kernel

theorem select_result_dispatch (s : Cpu) (live : s.ms = none)
    (landing : canonical (s.rip + 38) = true) :
    step selectResultInstructions[1]! (step selectResultInstructions[0]! s) =
      (testRet s .d .rax 2).setRip
        (if errorBit s then s.rip + 38 else s.rip + 4) := by
  change step ⟨.jcc .s 34, 2⟩ (step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s) = _
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    signed_result_dispatch s live 2 34 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using landing)


end Discv5.ShellReceive.MacOS.X86_64
