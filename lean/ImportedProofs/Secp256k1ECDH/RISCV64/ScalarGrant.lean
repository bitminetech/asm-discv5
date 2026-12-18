import ImportedProofs.Secp256k1ECDH.RISCV64.ScalarInputs

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations execute)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Secp256k1PublicKey.RISCV64 (readScalar)

def scalarBytes := (instructions.drop 20).take 114
def scalarImage (base : Addr) : Images Unit where
  bytes _ := scalarBytes
  address _ := base + 0x2c#64
  decoder _ := Secp256k1PointMul.RISCV64.decodeChunk

def scalarOps : List Op :=
  (readScalar 0).map Op.core ++ readOrderAddress ++
    (compareCode ++ gateCode).map (fun op => .core (.core op))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem scalar_checked (base : Addr) :
    checkFragment (scalarImage base) () 0 scalarOps = true ∧ scalarOps.length = 114 := by
  change checkFragment (scalarImage 0) () 0 scalarOps = true ∧ scalarOps.length = 114
  decide +kernel

private theorem byte_run (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = runDecoded ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (op.step s)

private theorem compare_run (ops : List BaseOp) (s : CPU) :
    execute (ops.map (fun op => .core (.core op))) s = Crypto.Poly1305.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (op.step s)

theorem scalar_run (u : CPU) : execute scalarOps u = dispatched u := by
  have append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
    simp only [execute, List.foldl_append]
  rw [scalarOps, append, append, byte_run, compare_run]
  rfl

theorem scalar_replay {base : Addr} {u : CPU} (pc : u.pc = base + 0x2c#64)
    (loaded : Loaded (scalarImage base) u.mem) (code : CodeGrants scalarBytes (base + 0x2c#64) u)
    (grants : DataGrants scalarOps u) :
    Replay (scalarImage base) u (observations scalarOps u) (dispatched u) ∧
      (observations scalarOps u).length = 114 := by
  have origin : u.pc = (scalarImage base).address () + BitVec.ofNat 64 0 := by
    rw [pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
  have count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons op rest ih => exact congrArg Nat.succ (ih (op.step s))
  rw [← scalar_run, count]
  exact ⟨fragment_replay (scalar_checked base).1 origin loaded code grants, (scalar_checked base).2⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
