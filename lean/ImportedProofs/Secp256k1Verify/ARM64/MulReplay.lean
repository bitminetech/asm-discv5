import ImportedProofs.Secp256k1Verify.ARM64.MulAdmission

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.ARM64 (pointAt ValueAt)
open Secp256k1PointMul (scalarMul)
open Secp256k1PointDouble (Valid)
open Secp256k1PointAffine.ARM64 (readLimbs_octets_eq)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem valueAt_octets {m n : Arm64.Memory} {r : Region}
    (valid : r.Valid) (same : ∀ p, r.Contains p → m.read8 p = n.read8 p)
    (off : Nat) (fit : off + 32 ≤ r.bytes) :
    ValueAt m (r.base + BitVec.ofNat 64 off) = ValueAt n (r.base + BitVec.ofNat 64 off) := by
  apply congrArg Words.value
  apply readLimbs_octets_eq
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset _ valid _ (by omega))

structure ProductReturn (site : Site) (base : Word) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site.offset + 4)
  stack : t.sp = s.sp
  live : t.status = .Running
  output : t.readReg64 .x22 = s.readReg64 .x22
  table : t.readReg64 .x26 = s.readReg64 .x26
  result : affine (pointAt t.mem (s.sp + BitVec.ofNat 64 site.destination)) =
    scalarMul (affine (pointAt s.mem (s.sp + BitVec.ofNat 64 site.other)))
      (ValueAt s.mem (s.sp + BitVec.ofNat 64 site.operand))
  valid : Valid (pointAt t.mem (s.sp + BitVec.ofNat 64 site.destination))
  reduced : Secp256k1PointMul.ARM64.Reduced t.mem (s.sp + BitVec.ofNat 64 site.destination)
  memory : ∀ p, ¬ (Crypto.HMACSHA256.stackRegion s.sp 928).Contains p →
    ¬ (⟨s.sp + BitVec.ofNat 64 site.destination, 96⟩ : Region).Contains p → t.mem.cells p = s.mem.cells p

def ProductTrace (base : Word) (product : Product) (s : State)
    (events : List InstructionObservation) : Prop :=
  ∃ (invocation : Secp256k1PointMul.ARM64.Invocation (base + BitVec.ofNat 64 pointMulOffset))
    (childTrace : List InstructionObservation) (out : State),
    invocation.cpu = scopedState (mulScope base product.site s) (product.site.enter s) ∧
    Secp256k1PointMul.ARM64.SerialEffect invocation childTrace out ∧
    events = ((Crypto.HMACSHA256.ARM64.decodedEvents product.site.arguments s ++
      [instructionObservation product.site.branch (runDecoded product.site.arguments s)]) ++ childTrace)

theorem Product.replay {base : Word} {s : State} (product : Product)
    (pc : s.pc = base + BitVec.ofNat 64 product.site.argumentOffset)
    (live : s.status = .Running) (code : (image base).CodeLoaded s.mem)
    (admit : MulAdmission base product.site s) :
    ∃ events out, LinkedExecution (images base) s events out ∧
      events.length = 4 + Secp256k1PointMul.ARM64.instructionCount ∧
      ProductReturn product.site base s out ∧ ProductTrace base product s events := by
  let site := product.site
  let u := site.enter s
  let scope := mulScope base site s
  let inv := admit.call
  have geometry : inv.cpu = scopedState scope u := admit.cpu
  have front := site.replay base s pc live code
  have regs := site.operands base s pc
  have second : u.readReg64 .x2 = s.sp + BitVec.ofNat 64 site.other := by
    simpa only [site, product.kind] using regs.second
  obtain ⟨trace, serial, effect⟩ := Secp256k1PointMul.ARM64.execute_serial inv
  have childPath := effect.run
  rw [geometry] at childPath
  obtain ⟨out, replay⟩ := scoped_replay childPath effect.returned.live admit.materialized
  have run := pointMul_replay (base := base) replay.native
  have destination : (Secp256k1PointMul.ARM64.destination inv.cpu).base =
      s.sp + BitVec.ofNat 64 site.destination := by
    rw [geometry]
    exact regs.destination
  have same p (own : (Secp256k1PointMul.ARM64.destination inv.cpu).Contains p) :
      serial.mem.read8 p = out.mem.read8 p := by
    rw [geometry] at own
    exact replay.memory.octets p (.inr (.inr own))
  have x := valueAt_octets inv.outputValid same 0 (by change 0 + 32 ≤ 96; decide)
  have y := valueAt_octets inv.outputValid same 32 (by change 32 + 32 ≤ 96; decide)
  have z := valueAt_octets inv.outputValid same 64 (by change 64 + 32 ≤ 96; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
  have outPoint : Secp256k1PointMul.ARM64.outputPoint inv serial =
      pointAt out.mem (s.sp + BitVec.ofNat 64 site.destination) := by
    change pointAt serial.mem (Secp256k1PointMul.ARM64.destination inv.cpu).base = _
    unfold pointAt
    rw [x, y, z, destination]
  have inputPoint : Secp256k1PointMul.ARM64.inputPoint inv =
      pointAt s.mem (s.sp + BitVec.ofNat 64 site.other) := by
    rw [Secp256k1PointMul.ARM64.inputPoint, geometry]
    change pointAt (scopedState scope u).mem (u.readReg64 .x2) = _
    unfold pointAt
    rw [scoped_value, scoped_value, scoped_value, second, regs.memory]
  have scalar : Secp256k1PointMul.ARM64.scalarAt inv.cpu =
      ValueAt s.mem (s.sp + BitVec.ofNat 64 site.operand) := by
    rw [geometry]
    change ValueAt (scopedState scope u).mem (u.readReg64 .x1) = _
    rw [scoped_value, regs.first, regs.memory]
  refine ⟨_, out, front.append run, ?_, ⟨replay.pc.trans (effect.returned.pc.trans ?_),
    replay.stack.trans (effect.returned.sp.trans ?_), replay.live.trans effect.returned.live,
    (replay.readRegister _).trans ((effect.returned.registers 5).trans ?_),
    (replay.readRegister _).trans ((effect.returned.registers 9).trans ?_), ?_, outPoint ▸ effect.output.valid, ?_, ?_⟩,
    ⟨inv, trace, serial, geometry, effect, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length, effect.steps]
    cases product <;> rfl
  · rw [geometry]
    exact regs.lr
  · rw [geometry]
    exact regs.stack
  · rw [geometry]
    exact regs.outPtr
  · rw [geometry]
    exact regs.orderPtr
  · simpa only [outPoint, inputPoint, scalar] using effect.output.value
  · have r := effect.output.reduced
    refine ⟨?_, ?_, ?_⟩
    · change ValueAt out.mem (s.sp + BitVec.ofNat 64 site.destination) < _
      rw [← destination, ← x]
      exact r.x
    · change ValueAt out.mem ((s.sp + BitVec.ofNat 64 site.destination) + 32#64) < _
      rw [← destination, ← y]
      exact r.y
    · change ValueAt out.mem ((s.sp + BitVec.ofNat 64 site.destination) + 64#64) < _
      rw [← destination, ← z]
      exact r.z
  · intro p awayStack awayResult
    rw [← regs.memory]
    apply replay.frame
    rintro (work | result)
    · exact awayStack (by simpa only [Secp256k1PointMul.ARM64.stack, regs.stack] using work)
    · exact awayResult (by simpa only [Secp256k1PointMul.ARM64.destination, regs.destination] using result)

end Discv5.Imported.Secp256k1Verify.ARM64
