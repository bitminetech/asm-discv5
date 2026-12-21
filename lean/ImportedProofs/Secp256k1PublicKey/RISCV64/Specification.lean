import ImportedProofs.Secp256k1PublicKey.RISCV64.NativeObservation
import ImportedProofs.Secp256k1PublicKey.RISCV64.SuccessPublic
import ImportedProofs.Secp256k1PublicKey.RISCV64.Platform
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access Reg memoryEvent)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.Baseline (Region BorrowScope CallAccess AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions FrameSlot frameSlots)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p :=
    (scalarRegion s).Contains p ∨ (orderRegion base).Contains p ∨
    (xyRecord base).Contains p ∨ (zRecord base).Contains p ∨ (⟨base, Crypto.Keccak256.byteLength instructions + 2⟩ : Region).Contains p ∨
    (∃ i, (paddedImage (mulFamily base) i).Contains p) ∨
    (∃ i, (paddedImage (affineFamily base) i).Contains p) ∨
    (Secp256k1PointMul.RISCV64.modulus (mulBase base)).Contains p ∨
    (Secp256k1PointMul.RISCV64.b3 (mulBase base)).Contains p ∨
    (affineField base).Contains p ∨ (affineExponent base).Contains p
  exclusive p := (fullStack s).Contains p ∨ (outputArea s).Contains p

/-- A nested call may protect additional caller memory while borrowing
    exactly the same scalar, output and stack. The standalone entry below
    instantiates the permission policy with the child's own scope. -/
structure CallIn (base : Addr) (policy : CPU → BorrowScope) where
  cpu : CPU
  body : BodyResources base cpu
  machine : RegisterMachine
  layout : TranslatedMemory
  ordinary : Addr → Prop
  platform : PeerPlatform layout ordinary machine cpu
  view : VirtualState layout machine cpu
  separate : ∀ p, (scopeAt base cpu).shared p → ¬ (scopeAt base cpu).exclusive p
  grants : ScopedPermissions (policy cpu) cpu.mem
  observed : ∀ p, layout.observed p → (policy cpu).protected p
  wrapperExtent : (wrapperText base).Valid
  wrapperReturn : ¬ (wrapperText base).Contains (cpu.reg 1)
  multiplyReturn : ∀ i, ¬ (paddedImage (mulFamily base) i).Contains (cpu.reg 1)
  affineReturn : ∀ i, ¬ (paddedImage (affineFamily base) i).Contains (cpu.reg 1)

abbrev NativeCall (base : Addr) := CallIn base (scopeAt base)

variable {policy : CPU → BorrowScope}

structure Environment {base : Addr} (c : CallIn base policy) where
  peer : Nat → Option (PeerWrite c.layout c.ordinary)
  event : Nat → (CPU × RegisterMachine) → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (policy c.cpu) (event tick state)

def Environment.segment {base : Addr} {c : CallIn base policy} (env : Environment c) (off len : Nat) :
    List (Option (PeerWrite c.layout c.ordinary)) :=
  (List.range' off len).map env.peer

@[simp] theorem Environment.segment_length {base : Addr} {c : CallIn base policy} (env : Environment c) (off len : Nat) :
    (env.segment off len).length = len := by simp [Environment.segment]

def rejectObservation (s : CPU) := (wrapperTrace rejectionOps s).map Prod.snd

inductive OutcomeTrace (base : Addr) (s : CPU) : List (List Access) → Prop
  | reject (invalid : ¬ validScalar (privateValue s)) : OutcomeTrace base s (rejectObservation s)
  | success (valid : validScalar (privateValue s)) (serial : SuccessSerial base s) :
      OutcomeTrace base s (successObservation serial)

noncomputable def latestAffine {base : Addr} {s : CPU} (serial : SuccessSerial base s) :=
  serial.children.affineStates.trace serial.children.affineEntry.scoped

inductive Retirements {base : Addr} (c : CallIn base policy) (env : Environment c) :
    List (List Access) → RegisterMachine → Prop
  | reject {final} (ran : WrapperPeerExecution c.layout c.ordinary c.machine
      (env.segment 0 rejectionOps.length) (wrapperTrace rejectionOps c.cpu) final) :
      Retirements c env (rejectObservation c.cpu) final
  | success {mulOut affineOut : CPU} {mulEvents affineEvents : List (List Access)}
      {m0 m1 m2 m3 final ast1 ast3}
      (preparing : WrapperPeerExecution c.layout c.ordinary c.machine
        (env.segment 0 throughMultiply.length) (wrapperTrace throughMultiply c.cpu) m0)
      (multiply : UserPeerTrace c.layout c.ordinary m0
        (env.segment throughMultiply.length mulEvents.length) mulEvents ast1 m1)
      (arguments : WrapperPeerExecution c.layout c.ordinary m1
        (env.segment (throughMultiply.length + mulEvents.length) throughAffine.length)
        (wrapperTrace throughAffine mulOut) m2)
      (affine : UserPeerTrace c.layout c.ordinary m2
        (env.segment (throughMultiply.length + mulEvents.length + throughAffine.length) affineEvents.length)
        affineEvents ast3 m3)
      (ending : WrapperPeerExecution c.layout c.ordinary m3
        (env.segment (throughMultiply.length + mulEvents.length + throughAffine.length + affineEvents.length)
          successExitOps.length) (wrapperTrace successExitOps affineOut) final) :
      Retirements c env ((wrapperTrace throughMultiply c.cpu).map Prod.snd ++ mulEvents ++
        (wrapperTrace throughAffine mulOut).map Prod.snd ++ affineEvents ++
        (wrapperTrace successExitOps affineOut).map Prod.snd) final

structure NativeSchedule {base : Addr} (c : CallIn base policy) (env : Environment c)
    (events : List (List Access)) (out : CPU × RegisterMachine) : Prop where
  retirements : Retirements c env events out.2
  first : ∀ group ∈ events, ∀ bytes, group.head? ≠ some (.fetch (c.cpu.reg 1) bytes)
  returned : out.1.pc = c.cpu.reg 1

structure NativeResult {base : Addr} (c : CallIn base policy) (out : CPU × RegisterMachine) : Prop where
  value : ∃ answer : Outcome, Matches (privateValue c.cpu) answer ∧
    out.1.reg 10 = answer.status.toBitVec ∧
    match answer with
    | .valid bytes => compressedAt out.1.mem (c.cpu.reg 11) = bytes
    | .invalid => ∀ p, (outputArea c.cpu).Contains p → out.1.mem.cells p = c.cpu.mem.cells p
  sp : out.1.reg 2 = c.cpu.reg 2
  saved : ∀ slot ∈ frameSlots, out.1.reg slot.register = c.cpu.reg slot.register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.1.reg r = c.cpu.reg r
  frame : ∀ p, ¬ (fullStack c.cpu).Contains p → ¬ (outputArea c.cpu).Contains p →
    out.1.mem.cells p = c.cpu.mem.cells p
  readOnly : ∀ p, (scopeAt base c.cpu).shared p → out.1.mem.cells p = c.cpu.mem.cells p
  key : ∀ p, (scalarRegion c.cpu).Contains p → out.1.mem.cells p = c.cpu.mem.cells p
  state : VirtualState c.layout out.2 out.1
  system : SystemRegistersAgree c.machine out.2
  metadata : RAMFrame c.ordinary c.machine out.2
  permissions : SamePermission c.cpu out.1

structure SamePublic {base : Addr} {other : CPU → BorrowScope}
    (left : CallIn base policy) (right : CallIn base other) : Prop where
  control : PublicEntry left.cpu right.cpu
  validity : validScalar (privateValue left.cpu) ↔ validScalar (privateValue right.cpu)

def specification : BorrowedNative where
  State := CPU × RegisterMachine
  Event := List Access
  Call := NativeCall
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses := nativeAccess
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := NativeResult
  stepBound _ := maxSteps
  scheduled := NativeSchedule
  costed := fun c env _ events out cost => NativeSchedule c env events out ∧ cost = events.length
  samePublic := SamePublic

end Discv5.Imported.Secp256k1PublicKey.RISCV64

namespace RISCV64.crypto_secp256k1_public_key

def linuxRequirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1PublicKey.RISCV64.specification.requirements

end RISCV64.crypto_secp256k1_public_key
