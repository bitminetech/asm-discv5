import ImportedProofs.Secp256k1LiftX.RISCV64.Tag
import Proofs.P256PointLoad.RISCVCoordinateCheck

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModPow.RISCV64 (decodeChunk run)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords modulusWordsAt loadCoordinate compareModulus
  errorStatus reject checkedCoordinate check_coordinate_effect)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.Keccak256 (byteLength)

def coordinateCode : List Op :=
  (loadCoordinate 1).map .core ++
    (compareModulus ++ [errorStatus, reject 0x102#64]).map (fun op => .core (.core op))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem coordinate_code_matches :
    ((instructions.drop 23).take 107).mapM decodeChunk = some coordinateCode ∧
      byteLength (instructions.take 23) = 0x38 ∧
      byteLength (instructions.take 130) = 0x1aa := by decide +kernel

private theorem read_transport (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    run (code.map .core) s = Crypto.AES128CTR.RISCV64.runDecoded code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (tail.map .core) (op.step s) = Crypto.AES128CTR.RISCV64.runDecoded tail (op.step s)
    exact ih (op.step s)

private theorem compare_transport (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    run (code.map (fun op => .core (.core op))) s = Crypto.Poly1305.RISCV64.execute code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (tail.map (fun op => .core (.core op))) (op.step s) =
      Crypto.Poly1305.RISCV64.execute tail (op.step s)
    exact ih (op.step s)

theorem coordinate_dispatch (s : CPU) :
    let x := digestWords s.mem (s.reg 18 + 1#64)
    let out := run coordinateCode s
    out.pc = s.pc + (if x.value < (modulusWordsAt s).value then 370#64 else 624#64) ∧
      comparisonWords out = x ∧ out.mem = s.mem ∧ out.reg 10 = 5#64 ∧
      out.reg 2 = s.reg 2 ∧ out.reg 27 = s.reg 27 ∧ out.reg 18 = s.reg 18 ∧ out.reg 9 = s.reg 9 := by
  have effects := check_coordinate_effect 1 0x102#64 s
  have identifies : run coordinateCode s = checkedCoordinate 1 0x102#64 s := by
    unfold coordinateCode checkedCoordinate
    have append (a b : List Op) (cpu : CPU) : run (a ++ b) cpu = run b (run a cpu) := by
      simp only [run, List.foldl_append]
    rw [append, read_transport, compare_transport]
  dsimp only
  rw [identifies]
  refine ⟨?_, effects.words, effects.memory, effects.status, effects.stack, effects.pool, effects.input, effects.output⟩
  rw [effects.pc]
  split <;> simp only [BitVec.add_assoc] <;> rfl

end Discv5.Imported.Secp256k1LiftX.RISCV64
