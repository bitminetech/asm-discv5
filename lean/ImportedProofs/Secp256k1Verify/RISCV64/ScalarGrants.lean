import ImportedProofs.Secp256k1Verify.RISCV64.LoadBE
import Proofs.AES128GHASH.RISCV64.DataGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open AES128GHASH.RV64 (loadBE GhashOp OperandGrants LoadRegs read_be_effect)

private theorem mapped_grants (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU)
    (grant : OperandGrants (code.map GhashOp.aes) s) : DataGrants (code.map Op.core) s := by
  induction code generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨grant.1, ih (op.step s) grant.2⟩

private theorem mapped_exec (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute (code.map Op.core) s = runDecoded code s := by
  simp only [Crypto.X25519.Invert.RISCV64.execute, runDecoded, List.foldl_map, Op.step]

theorem load_coordinate_grants (s : CPU) (src : Reg) (off : Nat)
    (word0 : LoadRegs 17 src 31) (word1 : LoadRegs 16 src 31)
    (word2 : LoadRegs 15 src 31) (word3 : LoadRegs 14 src 31)
    (allowed : ∀ j < 32, (Access.read (s.reg src + BitVec.ofNat 64 (off + j)) .byte).permitted s.mem = true) :
    DataGrants (loadWords src off) s := by
  let a := runDecoded (loadBE 17 src 31 (BitVec.ofNat 64 off)) s
  let b := runDecoded (loadBE 16 src 31 (BitVec.ofNat 64 (off + 8))) a
  let c := runDecoded (loadBE 15 src 31 (BitVec.ofNat 64 (off + 16))) b
  have ae := read_be_effect s 17 src 31 (BitVec.ofNat 64 off) word0 7
  have be := read_be_effect a 16 src 31 (BitVec.ofNat 64 (off+8)) word1 7
  have ce := read_be_effect b 15 src 31 (BitVec.ofNat 64 (off+16)) word2 7
  simp only [loadWords, loadCoordinate, List.append_assoc, List.map_append, dataGrants_append, mapped_exec]
  change DataGrants _ s ∧ DataGrants _ a ∧ DataGrants _ b ∧ DataGrants _ c
  refine ⟨mapped_grants _ _ (AES128GHASH.RV64.load_be_grants _ _ _ _ _ word0 ?_),
    mapped_grants _ _ (AES128GHASH.RV64.load_be_grants _ _ _ _ _ word1 ?_),
    mapped_grants _ _ (AES128GHASH.RV64.load_be_grants _ _ _ _ _ word2 ?_),
    mapped_grants _ _ (AES128GHASH.RV64.load_be_grants _ _ _ _ _ word3 ?_)⟩
  · intro i within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allowed _ (by omega)
  · intro i within
    rw [show a.reg src = s.reg src from ae.2.1, show a.mem = s.mem from ae.2.2.1,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    exact allowed _ (by omega)
  · intro i within
    rw [show b.reg src = a.reg src from be.2.1, show b.mem = a.mem from be.2.2.1,
      show a.reg src = s.reg src from ae.2.1, show a.mem = s.mem from ae.2.2.1,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    exact allowed _ (by omega)
  · intro i within
    rw [show c.reg src = b.reg src from ce.2.1, show c.mem = b.mem from ce.2.2.1,
      show b.reg src = a.reg src from be.2.1, show b.mem = a.mem from be.2.2.1,
      show a.reg src = s.reg src from ae.2.1, show a.mem = s.mem from ae.2.2.1,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    exact allowed _ (by omega)

end Discv5.Imported.Secp256k1Verify.RISCV64
