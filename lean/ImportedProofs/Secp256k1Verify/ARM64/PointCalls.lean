import ImportedProofs.Secp256k1Verify.ARM64.CallSites
import ImportedProofs.Secp256k1PointMul.ARM64.Functional
import ImportedProofs.Secp256k1PointAdd.ARM64.Functional
import ImportedProofs.Secp256k1PointAffine.ARM64.Baseline
import ImportedProofs.Secp256k1Decompress.ARM64.Frame

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Secp256k1Decompress.ARM64 (serial_frame)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow idle)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem Site.multiplyPoint (site : Site) {base : Word} {s : State}
    (kind : site.child = .scalar) (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (live : s.status = .Running) (code : (image base).CodeLoaded s.mem)
    (call : Secp256k1PointMul.ARM64.Invocation (base + BitVec.ofNat 64 pointMulOffset))
    (cpu : call.cpu = site.enter s) :
    ∃ events childEvents out, LinkedExecution (images base) s events out ∧
      events.length = 4 + Secp256k1PointMul.ARM64.instructionCount ∧
      Secp256k1PointMul.ARM64.SerialEffect call childEvents out ∧
      out.pc = base + BitVec.ofNat 64 (site.offset + 4) ∧ out.sp = s.sp ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x26 = s.readReg64 .x26 := by
  have front := site.replay base s pc live code
  have regs := site.operands base s pc
  obtain ⟨child, out, effect⟩ := Secp256k1PointMul.ARM64.execute_serial call
  have path := pointMul_replay (base := base) effect.run
  rw [cpu] at path
  have size : site.arguments.length = 3 := by simp [Site.arguments, kind]
  refine ⟨_, child, out, front.append path, ?_, effect, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, decodedEvents_length, size, effect.steps]
    rfl
  · exact effect.returned.pc.trans (by rw [cpu]; exact regs.lr)
  · exact effect.returned.sp.trans (by rw [cpu]; exact regs.stack)
  · exact (effect.returned.registers 5).trans (by rw [cpu]; exact regs.outPtr)
  · exact (effect.returned.registers 9).trans (by rw [cpu]; exact regs.orderPtr)

theorem add_points {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 Site.sum.argumentOffset) (live : s.status = .Running)
    (code : (image base).CodeLoaded s.mem)
    (call : Secp256k1PointAdd.ARM64.Invocation (base + BitVec.ofNat 64 pointAddOffset))
    (cpu : call.cpu = Site.sum.enter s) :
    ∃ events childEvents out, LinkedExecution (images base) s events out ∧
      events.length = 4 + Secp256k1PointAdd.ARM64.instructionCount ∧
      Secp256k1PointAdd.ARM64.SerialEffect call childEvents out ∧
      out.pc = base + 0x288#64 ∧ out.sp = s.sp ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x26 = s.readReg64 .x26 := by
  have front := Site.sum.replay base s pc live code
  have regs := Site.sum.operands base s pc
  obtain ⟨child, out, effect⟩ := Secp256k1PointAdd.ARM64.execute_serial call
  have path := pointAdd_replay (base := base) effect.run
  rw [cpu] at path
  refine ⟨_, child, out, front.append path, ?_, effect, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, decodedEvents_length, effect.steps]
    rfl
  · exact effect.returned.pc.trans (by rw [cpu]; exact regs.lr)
  · exact effect.returned.sp.trans (by rw [cpu]; exact regs.stack)
  · exact (effect.returned.registers 5).trans (by rw [cpu]; exact regs.outPtr)
  · exact (effect.returned.registers 9).trans (by rw [cpu]; exact regs.orderPtr)

def NormalizeTrace (s : State) (events : List InstructionObservation) : Prop :=
  ∃ (call : Secp256k1PointAffine.ARM64.WrapperEntry (Site.normalize.enter s))
    (phases : Secp256k1PointAffine.ARM64.FunctionalStages call.view),
    events = ((Crypto.HMACSHA256.ARM64.decodedEvents Site.normalize.arguments s ++
      [instructionObservation Site.normalize.branch (runDecoded Site.normalize.arguments s)]) ++
      Secp256k1PointAffine.ARM64.trace call.view.prefix phases.first.out)

theorem normalize_point {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 Site.normalize.argumentOffset) (live : s.status = .Running)
    (code : (image base).CodeLoaded s.mem)
    (call : Secp256k1PointAffine.ARM64.WrapperEntry (Site.normalize.enter s)) :
    ∃ events out, LinkedExecution (images base) s events out ∧ events.length ≤ 116673 ∧
      out.pc = base + 0x294#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x26 = s.readReg64 .x26 ∧
      Secp256k1PointAffine.ARM64.outputAffine (Site.normalize.enter s) out =
        Secp256k1PointAffine.ARM64.inputAffine (Site.normalize.enter s) ∧
      (∀ p, ¬ (Secp256k1PointAffine.ARM64.executionScope (Site.normalize.enter s)).exclusive p →
        out.mem.cells p = s.mem.cells p) ∧ NormalizeTrace s events := by
  let u := Site.normalize.enter s
  let scope := Secp256k1PointAffine.ARM64.executionScope u
  have self : ChildBorrow scope scope := ⟨fun _ p => p, fun _ p => p⟩
  have front := Site.normalize.replay base s pc live code
  have regs := Site.normalize.operands base s pc
  obtain ⟨phases⟩ := call.view.functionalStages
  obtain ⟨out, scheduled, access, returned, _, output, _⟩ := call.scheduledStages self (idle scope) 0 phases
  have execution := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution scheduled returned.live
  have linked : LinkedExecution (images base) u
      (Secp256k1PointAffine.ARM64.trace call.view.prefix phases.first.out) out := by
    apply affine_replay
    simpa only [show (Site.normalize.enter s).pc = base + BitVec.ofNat 64 affineOffset from regs.pc] using execution
  have count := Secp256k1PointAffine.ARM64.trace_length call.view.prefix phases.first.out
  refine ⟨_, out, front.append linked, ?_, returned.pc.trans regs.lr, returned.stack.trans regs.stack,
    returned.live, (returned.preserved 5).trans regs.outPtr, (returned.preserved 9).trans regs.orderPtr,
    output, ?_, ⟨call, phases, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length]
    change 2 + 1 + (Secp256k1PointAffine.ARM64.trace call.view.prefix phases.first.out).length ≤ 116673
    omega
  · intro p outside
    exact (serial_frame execution _ access p outside).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)

end Discv5.Imported.Secp256k1Verify.ARM64
