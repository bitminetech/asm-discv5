import ImportedProofs.Secp256k1PointAdd.RISCV64.Child
import Proofs.RISCV64.LinkedExecution

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper
  | child (operation : Operation)

def imageBytes : Image → List (Array UInt8)
  | .wrapper => instructions
  | .child operation => childInstructions operation

def imageAddress (base : Addr) : Image → Addr
  | .wrapper => base
  | .child operation => base + BitVec.ofNat 64 (childOffset operation)

def familyAt (base : Addr) : Images Image where
  bytes := imageBytes
  address := imageAddress base
  decoder
    | .wrapper => decodeChunk
    | .child .add | .child .sub => fun chunk => (Crypto.AES128CTR.RISCV64.decodeChunk chunk).map .core
    | .child .mul => fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).map (fun op => .core (.core op))

def bodyStart : Nat := (entry.map Op.width).sum
def bodyEnd : Nat := 0x256

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem entry_checked : checkFragment (familyAt base) .wrapper 0 entry = true := by
  change checkFragment (familyAt 0) .wrapper 0 entry = true
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem leave_checked : checkFragment (familyAt base) .wrapper bodyEnd leave = true := by
  change checkFragment (familyAt 0) .wrapper bodyEnd leave = true
  decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem child_checked (op : Operation) : checkFragment (familyAt base) (.child op) 0 (childCode op) = true := by
  have invariant (image : Image) (atOff : Nat) (ops : List Op) :
      checkFragment (familyAt base) image atOff ops = checkFragment (familyAt 0) image atOff ops := by
    induction ops generalizing atOff with
    | nil => rfl
    | cons head tail ih =>
      rw [checkFragment, checkFragment, ih]
      rfl
  rw [invariant]
  cases op <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem checked_sites :
    stageSites.all (fun (stage, offset) =>
      checkFragment (familyAt 0) .wrapper (offset - 8) (arguments stage ++ [branch stage offset]) &&
      decide (8 ≤ offset ∧ offset < childOffset stage.operation)) = true := by
  decide +kernel

theorem site_checked {stage : Stage} {offset : Nat} (member : (stage, offset) ∈ stageSites) :
    checkFragment (familyAt base) .wrapper (offset - 8) (arguments stage ++ [branch stage offset]) = true ∧
    8 ≤ offset ∧ offset < childOffset stage.operation := by
  have found := List.all_eq_true.mp checked_sites (stage, offset) member
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using found

def callee (stage : Stage) (offset : Nat) (s : CPU) : CPU :=
  (branch stage offset).step (execute (arguments stage) s)

structure Called (stage : Stage) (base : Addr) (offset : Nat) (s t : CPU) : Prop where
  pc : t.pc = imageAddress base (.child stage.operation)
  link : t.reg 1 = base + BitVec.ofNat 64 (offset + 4)
  output : t.reg 10 = s.reg 2 + BitVec.ofNat 64 stage.result.offset
  left : t.reg 11 = operandPointer s stage.left
  right : t.reg 12 = operandPointer s stage.right
  modulus : t.reg 13 = s.reg 27
  memory : t.mem = s.mem
  retained : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → t.reg r = s.reg r

theorem called {base : Addr} {s : CPU} {stage : Stage} {offset : Nat}
    (member : (stage, offset) ∈ stageSites)
    (pc : s.pc = base + BitVec.ofNat 64 (offset - 8)) :
    Called stage base offset s (callee stage offset s) := by
  have site := site_checked (base := base) member
  have prepared := arguments_effect stage s
  let t := execute (arguments stage) s
  have atBranch : t.pc = base + BitVec.ofNat 64 offset := by
    rw [show t.pc = s.pc + 8#64 from prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.sub_add_cancel site.2.1]
  have branchEffect := Crypto.AES128CTR.RISCV64.aes_call_effect
    t (BitVec.ofNat 64 (childOffset stage.operation - offset))
  unfold callee branch
  rw [show (Op.core (Crypto.AES128CTR.RISCV64.aesCall _)).step t = _ from branchEffect]
  constructor
  · change t.pc + BitVec.ofNat 64 (childOffset stage.operation - offset) = _
    rw [atBranch, imageAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le (Nat.le_of_lt site.2.2)]
  · change (t.put 1 (t.pc + 4#64)).reg 1 = _
    simp [Crypto.RISCV64.reg_put, atBranch, BitVec.add_assoc, ← BitVec.ofNat_add]
  · change (t.put 1 (t.pc + 4#64)).reg 10 = _
    simpa [Crypto.RISCV64.reg_put] using prepared.output
  · change (t.put 1 (t.pc + 4#64)).reg 11 = _
    simpa [Crypto.RISCV64.reg_put] using prepared.left
  · change (t.put 1 (t.pc + 4#64)).reg 12 = _
    simpa [Crypto.RISCV64.reg_put] using prepared.right
  · change (t.put 1 (t.pc + 4#64)).reg 13 = _
    simpa [Crypto.RISCV64.reg_put] using prepared.modulus
  · exact prepared.memory
  · intro r link output left right modulus
    change (t.put 1 (t.pc + 4#64)).reg r = _
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simpa [Crypto.RISCV64.reg_put, zero, link] using prepared.retained r output left right modulus

end Discv5.Imported.Secp256k1PointAdd.RISCV64
