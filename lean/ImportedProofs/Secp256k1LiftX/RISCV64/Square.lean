import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import Proofs.P256PointLoad.RISCVFinish

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.P256.PointLoad.RISCV64 (scanWord xorCoordinate errorStatus slotWords)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

def compareSquare : List Crypto.Poly1305.RISCV64.Op :=
  [scanWord 14 96, scanWord 15 104, scanWord 16 112, scanWord 17 120] ++
    xorCoordinate 14 32 ++ xorCoordinate 15 40 ++ xorCoordinate 16 48 ++ xorCoordinate 17 56 ++
    [scalar (.or 14 14 15) 2, scalar (.or 16 16 17) 4, scalar (.or 14 14 16) 4, errorStatus]

def rejectSquare : Crypto.Poly1305.RISCV64.Op := scalar (.branch .ne 14 0 116) 2

def squareCode : List Crypto.X25519.Invert.RISCV64.Op :=
  (compareSquare ++ [rejectSquare]).map (fun op => .core (.core op))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem square_code_checked (base : Crypto.RISCV64.Addr) :
    checkFragment (images base) .lift 0x208 squareCode = true := by
  change checkFragment (images 0) .lift 0x208 squareCode = true
  decide +kernel

private theorem run_poly (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    run (code.map (fun op => .core (.core op))) s = execute code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (tail.map (fun op => .core (.core op))) (op.step s) = execute tail (op.step s)
    exact ih (op.step s)

structure SquareScan (s t : CPU) : Prop where
  mask : t.reg 14 = differenceMask (slotWords s 96) (slotWords s 32)
  status : t.reg 10 = 5#64
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 44#64
  output : t.reg 9 = s.reg 9
  modulus : t.reg 27 = s.reg 27
  parity : t.reg 19 = s.reg 19

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
set_option linter.unusedSimpArgs false in
theorem scan_square (s : CPU) : SquareScan s (execute compareSquare s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [compareSquare, xorCoordinate, scanWord, errorStatus, execute,
    scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, slotWords, differenceMask, zero,
    BitVec.add_assoc, BitVec.reduceAdd, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_ofNat]

private theorem reject_effect (s : CPU) : rejectSquare.step s =
    s.advance (if s.reg 14 = 0#64 then 2 else 116) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases mask : s.reg 14#5 = 0#64 <;>
    simp [rejectSquare, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, zero, mask, CPU.advance]

private theorem execute_branch (s : CPU) :
    execute (compareSquare ++ [rejectSquare]) s = rejectSquare.step (execute compareSquare s) := by
  simp [execute, List.foldl_append]

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute
noncomputable section
local instance (a b : Crypto.P256.ModAdd.Words) : Decidable (a = b) := Classical.propDecidable _

set_option maxHeartbeats 5000000 in
theorem square_gate (s : CPU) :
    let t := run squareCode s
    t.pc = s.pc + (if slotWords s 96 = slotWords s 32 then 46#64 else 160#64) ∧
      t.mem = s.mem ∧ t.reg 10 = 5#64 ∧ t.reg 2 = s.reg 2 ∧
      t.reg 9 = s.reg 9 ∧ t.reg 27 = s.reg 27 ∧ t.reg 19 = s.reg 19 := by
  dsimp only
  rw [squareCode, run_poly]
  rw [execute_branch, reject_effect]
  have scan := scan_square s
  refine ⟨?_, scan.memory, scan.status, scan.stack, scan.output, scan.modulus, scan.parity⟩
  change (execute compareSquare s).pc + _ = _
  rw [scan.pc, scan.mask]
  by_cases equal : slotWords s 96 = slotWords s 32
  · rw [if_pos ((mask_zero _ _).2 equal), if_pos equal, BitVec.add_assoc]
    rfl
  · have nonzero : differenceMask (slotWords s 96) (slotWords s 32) ≠ 0#64 :=
      fun h => equal ((mask_zero _ _).1 h)
    rw [if_neg nonzero, if_neg equal, BitVec.add_assoc]
    rfl
end

end Discv5.Imported.Secp256k1LiftX.RISCV64
