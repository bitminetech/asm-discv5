import ImportedProofs.Secp256k1Verify.ARM64.AddAdmission

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Secp256k1PointAdd (Adds)
open Secp256k1PointAdd.ARM64 (source destination pointAt ValueAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

structure SumReturn (base : Word) (s t : State) : Prop where
  pc : t.pc = base + 0x288#64
  stack : t.sp = s.sp
  live : t.status = .Running
  output : t.readReg64 .x22 = s.readReg64 .x22
  table : t.readReg64 .x26 = s.readReg64 .x26
  result : Adds (pointAt s.mem (s.sp + 192#64)) (pointAt s.mem (s.sp + 288#64))
    (pointAt t.mem (s.sp + 384#64))
  reduced : Secp256k1PointMul.ARM64.Reduced t.mem (s.sp + 384#64)
  memory : ∀ p, ¬ (Crypto.HMACSHA256.stackRegion s.sp 544).Contains p →
    ¬ (⟨s.sp + 384#64, 96⟩ : Region).Contains p → t.mem.cells p = s.mem.cells p

def SumTrace (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ (invocation : Secp256k1PointAdd.ARM64.Invocation (base + BitVec.ofNat 64 pointAddOffset))
    (childTrace : List InstructionObservation) (out : State),
    invocation.cpu = scopedState (sumScope base s) (Site.sum.enter s) ∧
    Secp256k1PointAdd.ARM64.SerialEffect invocation childTrace out ∧
    events = ((Crypto.HMACSHA256.ARM64.decodedEvents Site.sum.arguments s ++
      [instructionObservation Site.sum.branch (runDecoded Site.sum.arguments s)]) ++ childTrace)

theorem sum_replay {base : Word} {s : State}
    (pc : s.pc = base + 0x278#64) (live : s.status = .Running) (code : (image base).CodeLoaded s.mem)
    (admit : SumAdmission base s) :
    ∃ events out, LinkedExecution (images base) s events out ∧
      events.length = 4 + Secp256k1PointAdd.ARM64.instructionCount ∧ SumReturn base s out ∧ SumTrace base s events := by
  let u := Site.sum.enter s
  let scope := sumScope base s
  let inv := admit.call
  have geometry : inv.cpu = scopedState scope u := admit.cpu
  have front := Site.sum.replay base s pc live code
  have regs := Site.sum.operands base s pc
  obtain ⟨trace, serial, effect⟩ := Secp256k1PointAdd.ARM64.execute_serial inv
  have childPath := effect.run
  rw [geometry] at childPath
  obtain ⟨out, step⟩ := scoped_replay childPath effect.returned.live admit.materialized
  have run := pointAdd_replay (base := base) step.native
  have outAddress : (destination inv.cpu).base = s.sp + 384#64 := by
    rw [geometry]
    exact regs.destination
  have same p (own : (destination inv.cpu).Contains p) : serial.mem.read8 p = out.mem.read8 p := by
    rw [geometry] at own
    exact step.memory.octets p (.inr (.inr own))
  have x := valueAt_octets inv.outputValid same 0 (by change 0 + 32 ≤ 96; decide)
  have y := valueAt_octets inv.outputValid same 32 (by change 32 + 32 ≤ 96; decide)
  have z := valueAt_octets inv.outputValid same 64 (by change 64 + 32 ≤ 96; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
  have outPoint : Secp256k1PointAdd.ARM64.outputPoint inv serial = pointAt out.mem (s.sp + 384#64) := by
    unfold Secp256k1PointAdd.ARM64.outputPoint pointAt
    rw [x, y, z, outAddress]
  have inPoint (i : Secp256k1PointAdd.ARM64.Input) : Secp256k1PointAdd.ARM64.inputPoint inv i =
      pointAt s.mem (s.sp + BitVec.ofNat 64 (sumInputOffset i)) := by
    rw [Secp256k1PointAdd.ARM64.inputPoint, geometry]
    change pointAt (scopedState scope u).mem (u.readReg64 i.register) = _
    have ptr : u.readReg64 i.register = s.sp + BitVec.ofNat 64 (sumInputOffset i) := by
      cases i
      · exact regs.first
      · exact regs.second
    unfold pointAt
    rw [scoped_value, scoped_value, scoped_value, ptr, regs.memory]
  refine ⟨_, out, front.append run, ?_, ⟨step.pc.trans (effect.returned.pc.trans ?_),
    step.stack.trans (effect.returned.sp.trans ?_), step.live.trans effect.returned.live,
    (step.readRegister _).trans ((effect.returned.registers 5).trans ?_),
    (step.readRegister _).trans ((effect.returned.registers 9).trans ?_), ?_, ?_, ?_⟩, ⟨inv, trace, serial, geometry, effect, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length, effect.steps]
    rfl
  · rw [geometry]
    exact regs.lr
  · rw [geometry]
    exact regs.stack
  · rw [geometry]
    exact regs.outPtr
  · rw [geometry]
    exact regs.orderPtr
  · have first : Secp256k1PointAdd.ARM64.inputPoint inv .first = pointAt s.mem (s.sp + 192#64) := inPoint .first
    have second : Secp256k1PointAdd.ARM64.inputPoint inv .second = pointAt s.mem (s.sp + 288#64) := inPoint .second
    rw [← first, ← second, ← outPoint]
    exact effect.output.adds
  · refine ⟨?_, ?_, ?_⟩
    · change ValueAt out.mem (s.sp + 384#64) < _
      rw [← outAddress, ← x]
      exact effect.output.reducedX
    · change ValueAt out.mem ((s.sp + 384#64) + 32#64) < _
      rw [← outAddress, ← y]
      exact effect.output.reducedY
    · change ValueAt out.mem ((s.sp + 384#64) + 64#64) < _
      rw [← outAddress, ← z]
      exact effect.output.reducedZ
  · intro p awayStack awayResult
    rw [← regs.memory]
    apply step.frame
    rintro (work | result)
    · exact awayStack (by simpa only [Secp256k1PointAdd.ARM64.stack, Crypto.HMACSHA256.stackRegion, regs.stack] using work)
    · exact awayResult (by simpa only [destination, regs.destination] using result)

end Discv5.Imported.Secp256k1Verify.ARM64
