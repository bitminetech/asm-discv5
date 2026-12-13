import ImportedProofs.Secp256k1PointAffine.ARM64.PowerReplay

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

theorem readLimbs_octets_eq (a b : Arm64.Memory) (address : Word)
    (bytes : OctetsOnRange a b address 32) :
    readLimbs a address = readLimbs b address := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      a.read64 (address + BitVec.ofNat 64 off) = b.read64 (address + BitVec.ofNat 64 off) := by
    apply readSized_octets_eq a b _ .X64 false
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytes _ (by change i < 8 at inside; omega)
  have first := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.returned

theorem PowerReplayResult.bytes {base : Word} {call : PowerInvocation base} {actual out : Arm64.State}
    {parent : BorrowScope} (r : PowerReplayResult call actual out parent) :
    toLE 32 (readLimbs out.mem (call.cpu.readReg64 .x0)).value = call.expected := by
  have bytes : OctetsOnRange call.returned.mem out.mem (call.cpu.readReg64 .x0) 32 := by
    intro i inside
    have owned := caller_region_contains_offset _ call.outputValid i inside
    exact r.memory.octets _ (.inr (.inr owned))
  have equal : readLimbs call.returned.mem (call.cpu.readReg64 .x0) =
      readLimbs out.mem (call.cpu.readReg64 .x0) :=
    readLimbs_octets_eq _ _ _ bytes
  have encoded := congrArg (fun words : Crypto.P256.ModAdd.Words => toLE 32 words.value) equal
  have hold : SameCellsOn (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) call.cpu).protected
      call.returned.mem call.returned.mem := fun _ _ => rfl
  exact encoded.symm.trans (call.result_bytes hold)

theorem PowerReplayResult.value {base : Word} {call : PowerInvocation base} {actual out : Arm64.State}
    {parent : BorrowScope} (r : PowerReplayResult call actual out parent) :
    (readLimbs out.mem (call.cpu.readReg64 .x0)).value =
      Crypto.P256.ModPow.referenceValue (Crypto.P256.ModPow.ARM64.modulusValue call.cpu)
        (Crypto.P256.ModPow.ARM64.originalBase call.cpu) (Crypto.P256.ModPow.ARM64.exponentInput call.cpu) := by
  let modulus := Crypto.P256.ModPow.ARM64.modulusValue call.cpu
  let z := Crypto.P256.ModPow.ARM64.originalBase call.cpu
  let exponent := Crypto.P256.ModPow.ARM64.exponentInput call.cpu
  have mBound : modulus < 256 ^ 32 := (readLimbs call.cpu.mem (call.cpu.readReg64 .x3)).value_lt
  have zBound : z < 256 ^ 32 := (Crypto.P256.ModPow.ARM64.baseInput call.cpu).value_lt
  have eBound : exponent < 256 ^ 32 := (readLimbs call.cpu.mem (call.cpu.readReg64 .x2)).value_lt
  have bounded : Crypto.P256.ModPow.referenceValue modulus z exponent < 256 ^ 32 :=
    (Nat.mod_lt _ call.modulo.positive).trans mBound
  have resultBound : (readLimbs out.mem (call.cpu.readReg64 .x0)).value < 256^32 :=
    (readLimbs out.mem (call.cpu.readReg64 .x0)).value_lt
  have bytes := congrArg ofLE r.bytes
  change ofLE (toLE 32 (readLimbs out.mem (call.cpu.readReg64 .x0)).value) =
    ofLE (Crypto.P256.ModPow.referenceBytes (toLE 32 modulus) (toLE 32 z) (toLE 32 exponent)) at bytes
  simpa only [Crypto.P256.ModPow.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt zBound, Nat.mod_eq_of_lt eBound,
    Nat.mod_eq_of_lt resultBound, Nat.mod_eq_of_lt bounded] using bytes

private theorem state_stack {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out) : out.sp = serial.sp := by
  simpa only [projection_sp] using (congrArg Arm64.State.sp cpu).symm

private theorem state_register {serial out : Arm64.State} (reg : Arm64.Reg)
    (cpu : CPUProjection serial = CPUProjection out) : out.readReg64 reg = serial.readReg64 reg := by
  simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 reg) cpu).symm

theorem PowerReplayResult.stack {base : Word} {call : PowerInvocation base} {actual out : Arm64.State}
    {parent : BorrowScope} (r : PowerReplayResult call actual out parent) :
    out.sp = call.cpu.sp := by
  have kept : call.returned.sp = call.cpu.sp := call.returned_stack
  exact (state_stack (serial := call.returned) r.cpu).trans kept

theorem PowerReplayResult.saved {base : Word} {call : PowerInvocation base} {actual out : Arm64.State}
    {parent : BorrowScope} (r : PowerReplayResult call actual out parent) (i : Fin 12) :
    out.readReg64 (savedRegister i.val) = call.cpu.readReg64 (savedRegister i.val) := by
  have kept : call.returned.readReg64 (savedRegister i.val) = call.cpu.readReg64 (savedRegister i.val) :=
    call.restore_register i
  exact (state_register (serial := call.returned) (savedRegister i.val) r.cpu).trans kept

end Discv5.Imported.Secp256k1PointAffine.ARM64
