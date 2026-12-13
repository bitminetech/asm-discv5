import ImportedProofs.Secp256k1Verify.ARM64.CallSites
import Proofs.P256ModPow.ARMResult
import ImportedProofs.Secp256k1Verify.ARM64.ScopedReplay
import ImportedProofs.Secp256k1PointAffine.ARM64.PowerEffect

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (Invocation modulusValue originalBase exponentInput scopeAt)
open Crypto.Baseline (BorrowScope)
open Secp256k1PointAffine.ARM64 (readLimbs_octets_eq)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Secp256k1LiftX.ARM64 (powAddress power_replay)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem order_pow_address (base : Word) : powAddress (base + 0x320#64) = base + 0xd40#64 := by
  change base + 0x320#64 + 0xa20#64 = _
  rw [BitVec.add_assoc]
  rfl

def inversePower (s : State) : Nat :=
  Crypto.P256.ModPow.referenceValue (readLimbs s.mem (s.readReg64 .x26)).value
    (readLimbs s.mem (s.sp + 736#64)).value
    (readLimbs s.mem (s.pc + 0x120c#64)).value

structure Powered (base : Word) (s t : State) : Prop where
  pc : t.pc = base + 0x1e0#64
  stack : t.sp = s.sp
  live : t.status = .Running
  outPtr : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  output : (readLimbs t.mem (s.sp + 640#64)).value = inversePower s
  frame : ∀ p, ¬ (Crypto.HMACSHA256.stackRegion s.sp 160).Contains p →
    ¬ (⟨s.sp + 640#64, 32⟩ : Crypto.Baseline.Region).Contains p → t.mem.cells p = s.mem.cells p

attribute [local irreducible] runDecoded Invocation.returned

theorem replay_power {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.P256.ModPow.ARM64.imageAt (base + 0xd40#64)) s events t) :
    LinkedExecution (images base) s events t := by
  apply lift_replay
  apply power_replay
  change LinkedExecution (Crypto.P256.ModPow.ARM64.imageAt (powAddress (base + 0x320#64))) s events t
  rwa [order_pow_address]

theorem scoped_limbs (scope : BorrowScope) (s : State) (p : Word) :
    readLimbs (scopedState scope s).mem p = readLimbs s.mem p :=
  readLimbs_octets_eq _ _ _ (fun _ _ => rfl)

theorem power_value {base : Word} (call : Invocation base) :
    (readLimbs call.returned.mem (call.cpu.readReg64 .x0)).value =
      Crypto.P256.ModPow.referenceValue (modulusValue call.cpu) (originalBase call.cpu)
        (exponentInput call.cpu) := by
  have bytes := call.result_bytes (out := call.returned) (fun _ _ => rfl)
  have result := congrArg ofLE bytes
  have m : modulusValue call.cpu < 256 ^ 32 := (readLimbs call.cpu.mem (call.cpu.readReg64 .x3)).value_lt
  have x : originalBase call.cpu < 256 ^ 32 := (readLimbs call.cpu.mem (call.cpu.readReg64 .x1)).value_lt
  have e : exponentInput call.cpu < 256 ^ 32 := (readLimbs call.cpu.mem (call.cpu.readReg64 .x2)).value_lt
  have value : (readLimbs call.returned.mem (call.cpu.readReg64 .x0)).value < 256 ^ 32 :=
    (readLimbs call.returned.mem (call.cpu.readReg64 .x0)).value_lt
  have bound : Crypto.P256.ModPow.referenceValue (modulusValue call.cpu) (originalBase call.cpu)
      (exponentInput call.cpu) < 256 ^ 32 := (Nat.mod_lt _ call.modulo.positive).trans m
  simpa only [Invocation.expected, Crypto.P256.ModPow.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt m, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt e, Nat.mod_eq_of_lt value,
    Nat.mod_eq_of_lt bound] using result

def orderPowerScope (base : Word) (s : State) : BorrowScope := scopeAt (base + 0xd40#64) (Site.inverse.enter s)

def PowerTrace (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ (call : Invocation (base + 0xd40#64)),
    call.cpu = scopedState (orderPowerScope base s) (Site.inverse.enter s) ∧
    events = ((decodedEvents Site.inverse.arguments s ++
      [instructionObservation Site.inverse.branch (runDecoded Site.inverse.arguments s)]) ++ call.trace)

theorem inverse_power {base : Word} {s : State}
    (pc : s.pc = base + 0x1cc#64) (live : s.status = .Running)
    (wrapper : (image base).CodeLoaded s.mem) (call : Invocation (base + 0xd40#64))
    (geometry : call.cpu = scopedState (orderPowerScope base s) (Site.inverse.enter s))
    (stable : ∀ p, (orderPowerScope base s).protected p → (Site.inverse.enter s).mem.isLazyFree p = false) :
    ∃ events out, LinkedExecution (images base) s events out ∧
      events.length ≤ 115755 ∧ Powered base s out ∧ PowerTrace base s events := by
  let u := Site.inverse.enter s
  let scope := orderPowerScope base s
  have atSite : s.pc = base + BitVec.ofNat 64 Site.inverse.argumentOffset := pc
  have callPath := Site.inverse.replay base s atSite live wrapper
  have regs := Site.inverse.operands base s atSite
  have childPath := call.execution
  rw [geometry] at childPath
  obtain ⟨out, child⟩ := scoped_replay childPath call.returned_status stable
  have path := replay_power (base := base) child.native
  have ptr : call.cpu.readReg64 .x0 = u.readReg64 .x0 := by rw [geometry]; rfl
  have result : (readLimbs out.mem (u.readReg64 .x0)).value = inversePower s := by
    have valid : (Crypto.P256.ModPow.ARM64.destination u).Valid := by
      have f := call.outputValid
      rw [geometry] at f
      exact f
    have same : readLimbs call.returned.mem (u.readReg64 .x0) = readLimbs out.mem (u.readReg64 .x0) := by
      apply readLimbs_octets_eq
      intro i fits
      exact child.memory.octets _ (.inr (.inr (caller_region_contains_offset _ valid i fits)))
    have numeric := power_value call
    rw [ptr, same] at numeric
    change (readLimbs out.mem (u.readReg64 .x0)).value =
      Crypto.P256.ModPow.referenceValue (readLimbs call.cpu.mem (call.cpu.readReg64 .x3)).value
        (readLimbs call.cpu.mem (call.cpu.readReg64 .x1)).value
        (readLimbs call.cpu.mem (call.cpu.readReg64 .x2)).value at numeric
    rw [geometry] at numeric
    change _ = Crypto.P256.ModPow.referenceValue (readLimbs (scopedState scope u).mem (u.readReg64 .x3)).value
      (readLimbs (scopedState scope u).mem (u.readReg64 .x1)).value
      (readLimbs (scopedState scope u).mem (u.readReg64 .x2)).value at numeric
    rw [scoped_limbs, scoped_limbs, scoped_limbs, regs.memory, regs.modulus, regs.first, regs.second] at numeric
    have exp : base + BitVec.ofNat 64 inverseExponentOffset = s.pc + 0x120c#64 := by
      rw [pc, BitVec.add_assoc]
      rfl
    rw [exp] at numeric
    exact numeric
  refine ⟨_, out, callPath.append path, ?_, ⟨child.pc.trans (call.returned_pc.trans ?_),
    child.stack.trans (call.returned_stack.trans ?_), child.live.trans call.returned_status,
    (child.readRegister _).trans ((call.restore_register 5).trans ?_),
    (child.readRegister _).trans ((call.restore_register 9).trans ?_), ?_, ?_⟩, ⟨call, geometry, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length]
    change 4 + 1 + call.trace.length ≤ 115755
    have := call.trace_bound
    omega
  · rw [geometry]
    exact regs.lr
  · rw [geometry]
    exact regs.stack
  · rw [geometry]
    exact regs.outPtr
  · rw [geometry]
    exact regs.orderPtr
  · change (readLimbs out.mem (s.sp + BitVec.ofNat 64 Site.inverse.destination)).value = inversePower s
    rwa [← regs.destination]
  · intro p stack output
    rw [← regs.memory]
    apply child.frame
    rintro (stackHit | outputHit)
    · exact stack (by simpa only [Crypto.P256.ModPow.ARM64.stack, regs.stack] using stackHit)
    · exact output (by simpa only [Crypto.P256.ModPow.ARM64.destination, regs.destination] using outputHit)

end Discv5.Imported.Secp256k1Verify.ARM64
