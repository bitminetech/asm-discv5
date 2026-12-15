import Proofs.Discv5ShellReceiveMacOSX86Timer
import Proofs.Discv5ShellReceiveMacOSX86Poll

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def threadHead : Ea := {base := some .rax, disp := 8}

def installCleanup : List Instr :=
  [⟨.mov .q (.mem (atStack 200)) (.reg .rax), 8⟩,
   ⟨.lea .q .rcx {ripRel := true, disp := 791}, 7⟩,
   ⟨.mov .q (.mem (atStack 176)) (.reg .rcx), 8⟩,
   ⟨.mov .q (.mem (atStack 208)) (.imm 0), 12⟩,
   ⟨.lea .q .rcx (atStack 160), 8⟩,
   ⟨.mov .q (.mem (atStack 184)) (.reg .rcx), 8⟩,
   ⟨.mov .q (.reg .rcx) (.mem threadHead), 4⟩,
   ⟨.mov .q (.mem (atStack 192)) (.reg .rcx), 8⟩,
   ⟨.lea .q .rcx (atStack 176), 8⟩,
   ⟨.mov .q (.mem threadHead) (.reg .rcx), 4⟩]

def unlinkCleanup : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (atStack 200)), 8⟩,
   ⟨.mov .q (.reg .rcx) (.mem (atStack 192)), 8⟩,
   ⟨.mov .q (.mem threadHead) (.reg .rcx), 4⟩,
   ⟨.lea .q .rdi (atStack 160), 8⟩]

theorem cleanup_decoded :
    ((linkedSites.drop 26).take 10).map Prod.snd = installCleanup ∧
    ((linkedSites.drop 118).take 4).map Prod.snd = unlinkCleanup ∧
    (linkedSites[196]!).2 = ⟨.jmp (.rel 22040), 5⟩ := by
  decide +kernel

theorem callback_relative (pc : Val) : pc + 118 + 7 + 791 = pc + 916 := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rfl

theorem stack_load64 (s : Cpu) (reg : GPR) (offset : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg reg) (.mem (atStack offset)), length⟩ s =
      {s with
        rip := s.rip + BitVec.ofNat 64 length
        regs := s.regs.set reg (s.mem.readSize .q (s.regs.rsp + offset))} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, atStack, Regs.get, Value.writeView, Cpu.readMem]

theorem head_load (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem threadHead), 4⟩ s =
      {s with rip := s.rip + 4, regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax + 8)}} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, threadHead, Regs.set, Regs.get, Value.writeView, Cpu.readMem]

theorem head_store (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem threadHead) (.reg .rcx), 4⟩ s =
      {s with rip := s.rip + 4, mem := s.mem.writeSize .q (s.regs.rax + 8) s.regs.rcx} := by
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, threadHead, Regs.get, full, Cpu.getReg]

theorem callback_address (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rcx {ripRel := true, disp := 791}, 7⟩ s =
      {s with rip := s.rip + 7, regs := {s.regs with rcx := s.rip + 798}} := by
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Ea.offset, Regs.set,
    Value.writeView, BitVec.add_assoc, BitVec.reduceAdd]

def installedCleanup (s : Cpu) : Cpu :=
  let stack := s.regs.rsp
  let thread := s.regs.rax
  let threadSaved := s.mem.writeSize .q (stack + 200) thread
  let callbackSaved := threadSaved.writeSize .q (stack + 176) (s.rip + 806)
  let bufferCleared := callbackSaved.writeSize .q (stack + 208) 0
  let argSaved := bufferCleared.writeSize .q (stack + 184) (stack + 160)
  let headSaved := argSaved.writeSize .q (stack + 192) (argSaved.readSize .q (thread + 8))
  {s with
    rip := s.rip + 75
    regs := {s.regs with rcx := stack + 176}
    mem := headSaved.writeSize .q (thread + 8) (stack + 176)}

set_option maxRecDepth 4096 in
theorem cleanup_installation (s : Cpu) (live : s.ms = none) :
    installCleanup.foldl (fun t i => step i t) s = installedCleanup s := by
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  simp only [installCleanup, List.foldl_cons, List.foldl_nil, stack_register, live, callback_address,
    stack_immediate, head_load, stack_address, head_store, Regs.get, Regs.set, installedCleanup,
    BitVec.add_assoc, BitVec.reduceAdd, full]
  rfl

def restoredCleanup (s : Cpu) : Cpu :=
  let thread := s.mem.readSize .q (s.regs.rsp + 200)
  let previous := s.mem.readSize .q (s.regs.rsp + 192)
  let restored := s.mem.writeSize .q (thread + 8) previous
  {s with
    rip := s.rip + 28
    regs := {s.regs with
      rax := thread
      rcx := previous
      rdi := s.regs.rsp + 160}
    mem := restored}

set_option maxRecDepth 2048 in
theorem cleanup_unlink (s : Cpu) (live : s.ms = none) :
    unlinkCleanup.foldl (fun t i => step i t) s = restoredCleanup s := by
  simp only [unlinkCleanup, List.foldl_cons, List.foldl_nil, stack_load64, live, head_store,
    stack_address, Regs.set, restoredCleanup, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

def cleanupParcel : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩,
   ⟨.mov .d (.reg .rdi) (.mem {base := some .rdi}), 2⟩]

theorem cleanup_callback_decode :
    ((linkedSites.drop 188).take 2).map Prod.snd = cleanupParcel ∧
    (linkedSites[190]!).2 = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ ∧
    (linkedSites[191]!).2 = ⟨.jcc .e 10, 2⟩ ∧
    (linkedSites[192]!).2 = ⟨.push .q (.reg .rdi), 1⟩ ∧
    (linkedSites[193]!).2 = ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ ∧
    (linkedSites[194]!).2 = ⟨.call (.rel 22070), 5⟩ ∧
    (linkedSites[195]!).2 = ⟨.pop .q (.reg .rdi), 1⟩ ∧
    (linkedSites[196]!).2 = ⟨.jmp (.rel 22040), 5⟩ := by decide +kernel

theorem cleanup_parcel (s : Cpu) (live : s.ms = none) :
    let out := cleanupParcel.foldl (fun t i => step i t) s
    out.rip = s.rip + 6 ∧ out.mem = s.mem ∧ out.regs.rsp = s.regs.rsp ∧
    out.regs.rax = s.mem.readSize .q (s.regs.rdi + 48) ∧
    out.regs.rdi = Value.trunc .d (s.mem.readSize .d s.regs.rdi) := by
  simp only [cleanupParcel, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Value.writeView, wellFormed2, Operand.isMem, Regs.get,
    Regs.set, Ea.addr, Ea.offset, Value.trunc, BitVec.add_assoc]

theorem cleanup_test (s : Cpu) (live : s.ms = none)
    (closeLanding : canonical (s.rip + 15) = true) :
    (step ⟨.jcc .e 10, 2⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s)).rip =
      if Value.isZero .q s.regs.rax then s.rip + 15 else s.rip + 5 := by
  rw [test_retired _ _ _ _ live]
  rw [step_jcc (s := testRet s .q .rax 3) (len := 2) .e 10 live (by
    intro _
    change canonical (s.rip + 3 + 2 + 10) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using closeLanding)]
  simp [testRet, Regs.get, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
    BitVec.and_assoc, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ShellReceive.MacOS.X86_64
