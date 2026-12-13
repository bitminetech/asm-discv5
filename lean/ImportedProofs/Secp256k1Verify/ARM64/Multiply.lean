import ImportedProofs.Secp256k1Verify.ARM64.CallSites
import ImportedProofs.Secp256k1Verify.ARM64.StackSlots
import ImportedProofs.Secp256k1PointAffine.ARM64.ProductEffect

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModMul.ARM64 (Operands serial_effect)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

abbrev orderMul : Routine := .lift (.arithmetic .mul)

theorem order_mul_image (base : Word) :
    images base orderMul = Crypto.P256.ModMul.ARM64.program (base + 0xe20#64) := by
  unfold images Secp256k1LiftX.ARM64.images Secp256k1LiftX.ARM64.powAddress
    Secp256k1LiftX.ARM64.childAddress Crypto.P256.ModPow.ARM64.imageAt Crypto.P256.ModPow.ARM64.multiplyBase
  simp only [BitVec.add_assoc]
  rfl

private theorem words_decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem mul_saved (s : State) :
    RegisterFrame nativeSaved s (runDecoded Crypto.P256.ModMul.ARM64.code s) :=
  decoded_register_frame _ _ s (by decide +kernel)

def Site.mulResult (site : Site) (s : State) : State :=
  runDecoded Crypto.P256.ModMul.ARM64.code (site.enter s)

def Site.mulValue (site : Site) (s : State) : Nat :=
  Crypto.P256.ModMul.referenceValue (readLimbs s.mem (s.readReg64 .x26)).value
    (readLimbs s.mem (s.sp + BitVec.ofNat 64 site.operand)).value
    (readLimbs s.mem (s.sp + BitVec.ofNat 64 site.other)).value

structure Multiplied (site : Site) (base : Word) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site.offset + 4)
  stack : t.sp = s.sp
  live : t.status = .Running
  outPtr : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  output : (readLimbs t.mem (s.sp + BitVec.ofNat 64 site.destination)).value = site.mulValue s
  memory : ∃ out : Words, t.mem = writeLimbs s.mem (s.sp + BitVec.ofNat 64 site.destination) out

def MultiplyTrace (site : Site) (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ trace, Crypto.Poly1305.ARM64.Replay (Crypto.P256.ModMul.ARM64.program (base + 0xe20#64))
      (site.enter s) Crypto.P256.ModMul.ARM64.code trace (site.mulResult s) ∧
    events = ((decodedEvents site.arguments s ++
      [instructionObservation site.branch (runDecoded site.arguments s)]) ++ trace)

attribute [local irreducible] runDecoded

theorem Site.multiply (site : Site) (base : Word) (s : State)
    (kind : site.child = .mul) (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (live : s.status = .Running) (wrapper : (image base).CodeLoaded s.mem)
    (child : (images base orderMul).CodeLoaded s.mem) (operands : Operands (site.enter s)) :
    ∃ events, LinkedExecution (images base) s events (site.mulResult s) ∧
      events.length ≤ 223 ∧ Multiplied site base s (site.mulResult s) ∧ MultiplyTrace site base s events := by
  let entry := site.enter s
  have regs : CallOperands site base s entry := site.operands base s pc
  have callPath := site.replay base s pc live wrapper
  have productPC : entry.pc = (base + 0xe20#64) + BitVec.ofNat 64 0 := by
    rw [regs.pc, kind]
    simp only [Child.entryOffset, BitVec.add_zero]
  have productCode := callPath.keeps_code child
  rw [order_mul_image] at productCode
  obtain ⟨words, written, bytes, returned, status⟩ := serial_effect entry operands
  have doneLive := status.trans (regs.status.trans live)
  have code := Crypto.P256.ModMul.ARM64.verified_code
  obtain ⟨trace, native⟩ := fragment_replay code.2 productPC productCode doneLive
  have nativeRun : LinkedExecution (images base) entry
      (decodedEvents Crypto.P256.ModMul.ARM64.code entry) (site.mulResult s) := by
    rw [← native.decoded_events]
    apply replay_linked (imageAt := images base) (routine := orderMul) (ops := Crypto.P256.ModMul.ARM64.code)
    · rw [order_mul_image]
      exact native
    · exact checkStraightLine_permitted code.2
  have count : site.arguments.length = 4 := by
    simp [Site.arguments, kind]
  have eventBound : ((decodedEvents site.arguments s ++
      [instructionObservation site.branch (runDecoded site.arguments s)]) ++
      decodedEvents Crypto.P256.ModMul.ARM64.code entry).length ≤ 223 := by
    rw [List.length_append, List.length_append, decodedEvents_length, decodedEvents_length, count, code.1]
    change 4 + 1 + 218 ≤ 223
    decide
  have writeResult : (site.mulResult s).mem = writeLimbs s.mem (s.sp + BitVec.ofNat 64 site.destination) words := by
    simpa only [regs.memory, regs.destination] using written
  have outValue : words.value = site.mulValue s := by
    have modulus := operands.inverseValid.positive
    rw [regs.memory, regs.modulus, kind] at modulus
    have left := regs.first
    have right := regs.second
    have constant := regs.modulus
    simp only [kind] at right constant
    rw [Crypto.P256.ModMul.referenceBytes, words_decode, words_decode, words_decode,
      left, right, constant, regs.memory] at bytes
    have value := congrArg ofLE bytes
    have bound : site.mulValue s < 256 ^ 32 := (Secp256k1PointAffine.ARM64.mul_bound _ _ _ modulus).trans
      (readLimbs s.mem (s.readReg64 .x26)).value_lt
    rw [words_decode, ofLE_toLE] at value
    change words.value = site.mulValue s % 256 ^ 32 at value
    rwa [Nat.mod_eq_of_lt bound] at value
  have saved := mul_saved entry
  refine ⟨_, callPath.append nativeRun, eventBound, ⟨returned.trans regs.lr, ?_, doneLive,
    (saved.regs 22#5 (by decide)).trans regs.outPtr,
    (saved.regs 26#5 (by decide)).trans regs.orderPtr, ?_, words, writeResult⟩, ⟨trace, native, ?_⟩⟩
  · exact (Crypto.P256.ModMul.ARM64.stack_preserved entry).trans regs.stack
  · rw [writeResult, Crypto.P256.ModPow.ARM64.limbs_written, outValue]
  · rw [native.decoded_events]

end Discv5.Imported.Secp256k1Verify.ARM64
