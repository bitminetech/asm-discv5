import ImportedProofs.Secp256k1LiftX.ARM64.RootCheck
import ImportedProofs.Secp256k1LiftX.ARM64.RejectTag
import ImportedProofs.Secp256k1LiftX.Arithmetic
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)

def afterSquareGate (s : State) := runDecoded Block.checkRoot.ops s

abbrev matchingSquare (s : State) : Prop :=
  difference (readLimbs s.mem (s.sp + 96#64)) (readLimbs s.mem (s.sp + 32#64)) = 0#64

structure RootChecked (base : Word) (s : State) : Prop where
  pc : (afterSquareGate s).pc = base + (if matchingSquare s then 0x138#64 else 0x1bc#64)
  stack : (afterSquareGate s).sp = s.sp
  memory : (afterSquareGate s).mem = s.mem
  status : (afterSquareGate s).status = .Running
  resultCode : (afterSquareGate s).readReg64 .x0 = 5#64
  output : (afterSquareGate s).readReg64 .x19 = s.readReg64 .x19
  parity : (afterSquareGate s).readReg64 .x21 = s.readReg64 .x21
  modulus : (afterSquareGate s).readReg64 .x28 = s.readReg64 .x28
  execution : LinkedExecution (images base) s (decodedEvents Block.checkRoot.ops s) (afterSquareGate s)

theorem root_checked {base : Word} {s : State}
    (pc : s.pc = base + 0xfc#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (squared : ReadBlock s.mem (s.sp + 96#64))
    (rhs : ReadBlock s.mem (s.sp + 32#64)) : RootChecked base s := by
  have scan := scan_square s squared rhs
  have state : afterSquareGate s =
      (runDecoded compareSquare s).setPC
        ((runDecoded compareSquare s).pc + if (runDecoded compareSquare s).readReg64 .x9 = 0#64
          then 4#64 else 0x88#64) := by
    rw [afterSquareGate, root_check_code, run_append, square_branch]
  have running : (afterSquareGate s).status = .Running := by
    rw [state]
    exact scan.live.trans live
  refine ⟨?_, ?_, ?_, running, ?_, ?_, ?_, ?_, ?_⟩
  · rw [afterSquareGate, square_gate s squared rhs, pc, BitVec.add_assoc]
    change base + (252#64 + if matchingSquare s then 60#64 else 192#64) = _
    split <;> rfl
  · rw [state]
    exact scan.stack
  · rw [state]
    exact scan.memory
  · rw [state, reg_set_pc]
    exact scan.code
  · rw [state, reg_set_pc]
    exact scan.output
  · rw [state, reg_set_pc]
    exact scan.parity
  · rw [state, reg_set_pc]
    exact scan.modulus
  · exact Block.checkRoot.replay (images base) .lift rfl pc loaded running

theorem square_matches_reference (s : State) (x : Nat)
    (squared : (readLimbs s.mem (s.sp + 96#64)).value =
      multiply (Crypto.P256.ModPow.encodeMont prime (rootCandidate x))
        (Crypto.P256.ModPow.encodeMont prime (rootCandidate x)))
    (radicand : (readLimbs s.mem (s.sp + 32#64)).value = Crypto.P256.ModPow.encodeMont prime (rhs x)) :
    matchingSquare s ↔ rootCandidate x ^ 2 % prime = rhs x := by
  change difference _ _ = 0#64 ↔ _
  rw [difference_zero, ← Crypto.P256.PointLoad.words_value_injective.eq_iff, squared, radicand]
  exact square_check x

structure SavedEntry (initial current : State) : Prop where
  stack : current.sp = initial.sp - 288#64
  access : ExitAccess current
  values : ∀ i : Fin 12,
    current.mem.read64 (current.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val)

structure NonsquareReturned (base : Word) (initial before : State) : Prop where
  execution : LinkedExecution (images base) before
    (decodedEvents Block.checkRoot.ops before ++ decodedEvents Block.leave.ops (afterSquareGate before))
    (runDecoded Block.leave.ops (afterSquareGate before))
  pc : (runDecoded Block.leave.ops (afterSquareGate before)).pc = initial.readReg64 .lr
  sp : (runDecoded Block.leave.ops (afterSquareGate before)).sp = initial.sp
  registers : ∀ i : Fin 12,
    (runDecoded Block.leave.ops (afterSquareGate before)).readReg64 (savedRegister i.val) =
      initial.readReg64 (savedRegister i.val)
  status : (runDecoded Block.leave.ops (afterSquareGate before)).status = .Running
  result : (runDecoded Block.leave.ops (afterSquareGate before)).readReg64 .x0 = 5#64
  memory : (runDecoded Block.leave.ops (afterSquareGate before)).mem = before.mem

theorem nonsquare_suffix {base : Word} {initial before : State}
    (tested : RootChecked base before) (saves : SavedEntry initial before)
    (loaded : (image base).CodeLoaded before.mem) (rejected : ¬ matchingSquare before) :
    NonsquareReturned base initial before := by
  have pc : (afterSquareGate before).pc = base + 0x1bc#64 := by
    rw [tested.pc, if_neg rejected]
  have access : ExitAccess (afterSquareGate before) := by
    constructor
    · rw [tested.stack]
      exact saves.access.aligned
    · intro i
      rw [tested.stack, tested.memory]
      exact saves.access.readable i
  have left := exit_effect _ access
  have live := left.status.trans tested.status
  refine ⟨tested.execution.append (Block.leave.replay (images base) .lift rfl pc
      (tested.execution.keeps_code loaded) live), ?_, ?_, ?_, live,
      left.statusCode.trans tested.resultCode, left.memory.trans tested.memory⟩
  · have link := saves.values ⟨1, by decide⟩
    change before.mem.read64 (before.sp + 192#64 + 8#64) = initial.readReg64 .lr at link
    rw [BitVec.add_assoc] at link
    rwa [left.pc, tested.stack, tested.memory]
  · rw [left.stack, tested.stack, saves.stack, BitVec.sub_add_cancel]
  · intro i
    rw [left.saved, tested.stack, tested.memory]
    exact saves.values i

end Discv5.Imported.Secp256k1LiftX.ARM64
