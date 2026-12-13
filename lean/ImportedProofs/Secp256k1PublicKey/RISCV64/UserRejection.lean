import ImportedProofs.Secp256k1PublicKey.RISCV64.Rejection
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserSequence

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrFromDigest (digestWords)
open Discv5.Reseed.RISCV64
open Crypto.Keccak256 (byteLength)
open Secp256k1PointDouble.RISCV64 (savedMemory)

def dispatchOps : List Op :=
  openFrame.map Op.core ++ (readScalar 0).map (fun op => .core (.core op)) ++
    readOrderAddress.map Op.core ++ (compareCode ++ gateCode).map (fun op => .core (.core (.core op)))

def rejectionOps : List Op := dispatchOps ++ closeFrame.map Op.core

set_option maxRecDepth 30000 in
theorem rejection_code :
    (instructions.take 130).mapM decodeChunk = some dispatchOps ∧
    (instructions.drop 242).mapM decodeChunk = some (closeFrame.map Op.core) ∧
    byteLength (instructions.take 242) = 0x338 ∧ rejectionOps.length = 145 := by decide +kernel

theorem core_execution (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    executeWrapper (ops.map Op.core) s = Crypto.X25519.Invert.RISCV64.execute ops s := by
  simp only [executeWrapper, List.foldl_map]
  rfl

theorem byte_execution (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    executeWrapper (ops.map fun op => .core (.core op)) s = Crypto.AES128CTR.RISCV64.runDecoded ops s := by
  simp only [executeWrapper, List.foldl_map]
  rfl

theorem comparison_execution (ops : List BaseOp) (s : CPU) :
    executeWrapper (ops.map fun op => .core (.core (.core op))) s = Crypto.Poly1305.RISCV64.execute ops s := by
  simp only [executeWrapper, List.foldl_map]
  rfl

private theorem execute_append (a b : List Op) (s : CPU) :
    executeWrapper (a ++ b) s = executeWrapper b (executeWrapper a s) := List.foldl_append

theorem rejection_execution (s : CPU) :
    executeWrapper rejectionOps s = Crypto.X25519.Invert.RISCV64.execute closeFrame (dispatched s) := by
  simp only [rejectionOps, dispatchOps, execute_append, core_execution, byte_execution, comparison_execution]
  rfl

set_option maxRecDepth 30000 in
theorem rejection_user_mode {layout : TranslatedMemory} {base : Addr} {s : CPU} {m : RegisterMachine}
    (view : VirtualState layout m s) (ready : WrapperReady layout base s rejectionOps)
    (pc : s.pc = base) (constants : (orderWordsAt (atCompare s)).value = order)
    (preserved : digestWords (savedMemory s) (s.reg 10) = digestWords s.mem (s.reg 10))
    (invalid : ¬ validScalar (digestWords s.mem (s.reg 10)).value)
    (link : (s.reg 1).toNat % 2 = 0) :
    ∃ native out, WrapperUserExecution layout m s rejectionOps native out ∧ Rejected s out := by
  obtain ⟨native, run⟩ := wrapper_user_execution view ready
  rw [rejection_execution] at run
  exact ⟨native, _, run, (rejected_effect (dispatch_effect pc constants preserved) invalid link).2⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64
