import ImportedProofs.Secp256k1PointMul.ARM64.AddCall
import ImportedProofs.Secp256k1PointMul.ARM64.Control

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length savedRegister)
open Crypto.P256.ModPow.ARM64 (address)
open Secp256k1PointDouble (Valid)
open Secp256k1PointAdd.ARM64 (Input)

structure CoreRegisters (s t : Arm64.State) : Prop where
  platform : t.readReg64 .x18 = s.readReg64 .x18
  output : t.readReg64 .x19 = s.readReg64 .x19
  scalar : t.readReg64 .x20 = s.readReg64 .x20
  counter : t.readReg64 .x21 = s.readReg64 .x21

theorem CoreRegisters.trans {s t u : Arm64.State} (h : CoreRegisters s t)
    (k : CoreRegisters t u) : CoreRegisters s u :=
  ⟨k.platform.trans h.platform, k.output.trans h.output, k.scalar.trans h.scalar, k.counter.trans h.counter⟩

theorem CoreRegisters.ofCallee {s t : Arm64.State} (platform : t.readReg64 .x18 = s.readReg64 .x18)
    (saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    CoreRegisters s t :=
  ⟨platform, saved 2, saved 3, saved 4⟩

def doubleEntry (s : Arm64.State) : Arm64.State := execute doubleJump (runDecoded doubleArguments s)
def addEntry (s : Arm64.State) : Arm64.State := execute addJump (runDecoded addArguments s)

private theorem no_stack_left (s : Arm64.State) :
    (accumulator s).base = coreSP s := by
  rw [local_base]
  simp [coreSP, Local.offset]

set_option maxRecDepth 14000 in
set_option linter.unusedSimpArgs false in
theorem double_args_effect (s : Arm64.State) :
    let t := runDecoded doubleArguments s
    t.readReg64 .x0 = s.sp ∧ t.readReg64 .x1 = s.sp ∧ t.sp = s.sp ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + 8 := by
  simp (config := {decide := true}) [doubleArguments, runDecoded, address, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, BitVec.add_assoc]

set_option maxRecDepth 14000 in
set_option linter.unusedSimpArgs false in
theorem add_args_effect (s : Arm64.State) :
    let t := runDecoded addArguments s
    t.readReg64 .x0 = s.sp + 96 ∧ t.readReg64 .x1 = s.sp ∧ t.readReg64 .x2 = s.sp + 192 ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + 12 := by
  simp (config := {decide := true}) [addArguments, runDecoded, address, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, BitVec.add_assoc]

def coreRegister (r : Nat) : Bool := r == 18 || r == 19 || r == 20 || r == 21

private theorem double_argument_registers (s : Arm64.State) :
    CoreRegisters s (doubleEntry s) := by
  have h := Crypto.AES128CTR.ARM64.decoded_register_frame coreRegister doubleArguments s (by decide +kernel)
  exact ⟨h.regs 18 rfl, h.regs 19 rfl, h.regs 20 rfl, h.regs 21 rfl⟩

private theorem add_argument_registers (s : Arm64.State) :
    CoreRegisters s (addEntry s) := by
  have h := Crypto.AES128CTR.ARM64.decoded_register_frame coreRegister addArguments s (by decide +kernel)
  exact ⟨h.regs 18 rfl, h.regs 19 rfl, h.regs 20 rfl, h.regs 21 rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem prepare_double {base : Word} {s : Arm64.State} (inv : Invocation base) (active : Active inv s)
    (pc : s.pc = base + 160) (reduced : Reduced s.mem (accumulator inv.cpu).base)
    (valid : Valid (pointAt s.mem (accumulator inv.cpu).base)) :
    let t := doubleEntry s
    DoubleReady inv t ∧ CoreRegisters s t ∧ t.mem = s.mem ∧
      LinkedExecution (images base) s (decodedEvents doubleArguments s ++
        [instructionObservation doubleJump (runDecoded doubleArguments s)]) t ∧
      (decodedEvents doubleArguments s ++ [instructionObservation doubleJump (runDecoded doubleArguments s)]).length = 3 := by
  let q := runDecoded doubleArguments s
  obtain ⟨r0, r1, sp, mem, status, qpc⟩ := double_args_effect s
  have call : q.pc = base + BitVec.ofNat 64 doubleCall := by rw [qpc, pc, BitVec.add_assoc]; rfl
  have qLive := status.trans active.live
  obtain ⟨dst, lr, jumpmem, jumpstatus⟩ := double_jump_effect call
  have first := wrapper_fragment double_preparation pc active.loaded qLive
  have branch := wrapper_step call (by decide : doubleCall < 2 ^ 64) double_call_decodes
    (.call _) (mem.symm ▸ active.loaded) qLive (jumpstatus.trans qLive)
  have walked := first.append branch
  have finalMem : (doubleEntry s).mem = s.mem := jumpmem.trans mem
  have atAcc : s.sp = (accumulator inv.cpu).base := active.stackAt.trans (no_stack_left _).symm
  have active' : Active inv (doubleEntry s) :=
    active.advance walked (jumpstatus.trans qLive) sp (fun p _ => congrArg (fun m => m.cells p) finalMem)
  refine ⟨⟨active', dst, lr, r1.trans atAcc, r0.trans atAcc, ?_, ?_⟩,
    double_argument_registers s, finalMem, walked, ?_⟩
  · rw [finalMem]
    exact reduced
  · rw [finalMem]
    exact valid
  · simp only [List.length_append, decodedEvents_length]
    rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem prepare_add {base : Word} {s : Arm64.State} (inv : Invocation base) (active : Active inv s)
    (pc : s.pc = base + 172) (reduced : ∀ i, Reduced s.mem (argumentRegion inv.cpu i).base)
    (valid : ∀ i, Valid (pointAt s.mem (argumentRegion inv.cpu i).base)) :
    let t := addEntry s
    AddReady inv t ∧ CoreRegisters s t ∧ t.mem = s.mem ∧
      LinkedExecution (images base) s (decodedEvents addArguments s ++
        [instructionObservation addJump (runDecoded addArguments s)]) t ∧
      (decodedEvents addArguments s ++ [instructionObservation addJump (runDecoded addArguments s)]).length = 4 := by
  let q := runDecoded addArguments s
  obtain ⟨r0, r1, r2, sp, mem, status, qpc⟩ := add_args_effect s
  have call : q.pc = base + BitVec.ofNat 64 addCall := by rw [qpc, pc, BitVec.add_assoc]; rfl
  have qLive := status.trans active.live
  obtain ⟨dst, lr, jumpmem, jumpstatus⟩ := add_jump_effect call
  have first := wrapper_fragment add_preparation pc active.loaded qLive
  have branch := wrapper_step call (by decide : addCall < 2 ^ 64) add_call_decodes
    (.call _) (mem.symm ▸ active.loaded) qLive (jumpstatus.trans qLive)
  have walked := first.append branch
  have finalMem : (addEntry s).mem = s.mem := jumpmem.trans mem
  have atAcc : s.sp = (accumulator inv.cpu).base := active.stackAt.trans (no_stack_left _).symm
  have atCand : s.sp + 96 = (candidate inv.cpu).base := by rw [active.stackAt, local_base]; rfl
  have atBase : s.sp + 192 = (basePoint inv.cpu).base := by rw [active.stackAt, local_base]; rfl
  have active' : Active inv (addEntry s) :=
    active.advance walked (jumpstatus.trans qLive) sp (fun p _ => congrArg (fun m => m.cells p) finalMem)
  refine ⟨⟨active', dst, lr, ?_, r0.trans atCand, ?_, ?_⟩,
    add_argument_registers s, finalMem, walked, ?_⟩
  · intro i
    cases i
    · exact r1.trans atAcc
    · exact r2.trans atBase
  · intro i
    rw [finalMem]
    exact reduced i
  · intro i
    rw [finalMem]
    exact valid i
  · simp only [List.length_append, decodedEvents_length]
    rfl

end Discv5.Imported.Secp256k1PointMul.ARM64
