import ImportedProofs.Secp256k1ECDH.RISCV64.Front
import ImportedProofs.Secp256k1ECDH.RISCV64.Peer

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Secp256k1PublicKey (validScalar order)
open Secp256k1PublicKey.RISCV64 (Op decodeChunk readScalar coordinate_keeps)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (scalar execute)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)
open Crypto.Keccak256 (byteLength)

def readOrderAddress : List Crypto.X25519.Invert.RISCV64.Op := [scalar (.auipc 30 0x2000) 4, scalar (.addi 30 30 0x66c#64) 4]

theorem order_decoding :
    ((instructions.drop 108).take 2).mapM decodeChunk = some (readOrderAddress.map Op.core) ∧
    byteLength (instructions.take 108) = 0x154 := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem order_address (s : CPU) :
    let t := execute readOrderAddress s
    t.pc = s.pc + 8#64 ∧ t.reg 30 = s.pc + 0x266c#64 ∧ t.mem = s.mem ∧
      t.reg 2 = s.reg 2 ∧ comparisonWords t = comparisonWords s := by
  simp (config := {decide := true}) [readOrderAddress, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, comparisonWords,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

def atCompare (s : CPU) := execute readOrderAddress (runDecoded (readScalar 0) s)
def dispatched (s : CPU) := Crypto.Poly1305.RISCV64.execute (compareCode ++ gateCode) (atCompare s)

structure ScalarChecked (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + (if validScalar (digestWords s.mem (s.reg 9)).value then 0x1ba#64 else 0x2ec#64)
  stack : t.reg 2 = s.reg 2
  status : t.reg 10 = 4#64
  scalar : comparisonWords t = digestWords s.mem (s.reg 9)
  memory : t.mem = s.mem

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem scalar_effect {base : Addr} {s : CPU} (pc : s.pc = base + 0x2c#64)
    (constants : (orderWordsAt (atCompare s)).value = order) :
    ScalarChecked base s (dispatched s) := by
  let key := runDecoded (readScalar 0) s
  have read := read_scalar s
  have address := order_address key
  obtain ⟨branch, mem, sp, words, status⟩ := validation_effect (atCompare s) constants
  have atPC : (atCompare s).pc = base + 0x15c#64 := by
    rw [show (atCompare s).pc = _ from address.1, show key.pc = _ from read.pc,
      pc]
    simp [BitVec.add_assoc]
  have atSP : (atCompare s).reg 2 = s.reg 2 :=
    address.2.2.2.1.trans (coordinate_keeps 0 s 2 (by decide) (by decide) (by decide)
      (by decide) (by decide))
  have atKey : comparisonWords (atCompare s) = digestWords s.mem (s.reg 9) := by
    rw [show comparisonWords (atCompare s) = comparisonWords key from address.2.2.2.2]
    rw [show comparisonWords key = _ from read.limbs]
    simp
  refine ⟨?_, sp.trans atSP, status, words.trans atKey,
      mem.trans (address.2.2.1.trans read.memory)⟩
  rw [show (dispatched s).pc = _ from branch, atKey, atPC]
  split <;> simp [BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem orderAddress_output (s : CPU) : (execute readOrderAddress s).reg 18 = s.reg 18 := by
  simp (config := {decide := true}) [readOrderAddress, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem comparison_output (s : CPU) (ops : List BaseOp)
    (h : ∀ o ∈ ops, ∀ t : CPU, (o.step t).reg 18 = t.reg 18) :
    (Crypto.Poly1305.RISCV64.execute ops s).reg 18 = s.reg 18 := by
  induction ops generalizing s with
  | nil => rfl
  | cons o tail ih =>
    change (Crypto.Poly1305.RISCV64.execute tail (o.step s)).reg 18 = _
    exact (ih _ (fun op hit => h op (List.mem_cons_of_mem _ hit))).trans (h _ List.mem_cons_self s)

set_option maxHeartbeats 7000000 in
set_option linter.unusedSimpArgs false in
theorem dispatched_output (s : CPU) : (dispatched s).reg 18 = s.reg 18 := by
  change (Crypto.Poly1305.RISCV64.execute (compareCode ++ gateCode) (atCompare s)).reg 18 = _
  have keeps : ∀ op ∈ compareCode ++ gateCode, ∀ t : CPU, (op.step t).reg 18 = t.reg 18 := by
    intro op hit t
    let lift (x : BaseOp) : Crypto.X25519.Invert.RISCV64.Op := .core (.core x)
    have target : ((compareCode ++ gateCode).all (fun x => (lift x).registerTarget != some (18#5))) = true := by
      decide +kernel
    exact (lift op).keeps_register t 18 (by simpa using List.all_eq_true.mp target op hit)
  exact (comparison_output (atCompare s) (compareCode ++ gateCode) keeps).trans
    ((orderAddress_output _).trans (coordinate_keeps 0 s 18
      (by decide) (by decide) (by decide) (by decide) (by decide)))

end Discv5.Imported.Secp256k1ECDH.RISCV64
