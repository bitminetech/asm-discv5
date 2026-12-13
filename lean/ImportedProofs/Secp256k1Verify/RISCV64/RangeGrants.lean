import ImportedProofs.Secp256k1Verify.RISCV64.SignatureCompare
import ImportedProofs.Secp256k1Verify.RISCV64.Publish
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def dataEvents : List Op → CPU → List Access
  | [], _ => []
  | op :: rest, s => (op.accesses s).drop 1 ++ dataEvents rest (op.step s)

theorem data_grants {ops : List Op} {s : CPU}
    (all : ∀ a ∈ dataEvents ops s, a.permitted s.mem = true) : DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨List.all_eq_true.mpr (fun a ha => all a (List.mem_append_left _ ha)), ih ?_⟩
    intro a ha
    have allowed := all a (List.mem_append_right _ ha)
    cases op with
    | core op => exact Crypto.AES128CTR.RISCV64.Op.permitted_after op s a allowed
    | shiftRight => exact allowed

def boundReads (p : Addr) : List Access := [0, 8, 16, 24].map fun off => .read (p + off) .double

set_option linter.unusedSimpArgs false in
theorem order_reads (s : CPU) : dataEvents compareModulus s = boundReads (s.reg 25) := by
  simp (config := {decide := true}) [compareModulus, compareFirst, compareNext, compareWord, dataEvents, boundReads,
    scalar, Op.step, Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load]

set_option linter.unusedSimpArgs false in
theorem half_order_reads (s : CPU) : dataEvents compareHalfOrder s = boundReads (s.reg 30) := by
  simp (config := {decide := true}) [compareHalfOrder, compareHalfFirst, compareHalfNext, compareWord, dataEvents, boundReads,
    scalar, Op.step, Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load]

set_option linter.unusedSimpArgs false in
theorem save_writes (s : CPU) (off : Addr) : dataEvents (storeScalar off) s =
    [0, 8, 16, 24].map fun j => Access.write (s.reg 2 + (off + j)) .double := by
  simp (config := {decide := true}) [storeScalar, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store]

end Discv5.Imported.Secp256k1Verify.RISCV64
