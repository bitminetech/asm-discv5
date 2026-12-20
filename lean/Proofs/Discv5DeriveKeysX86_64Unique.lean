import Proofs.Discv5DeriveKeysX86_64EndPublic

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Keccak256 (byteLength instructionAt fetchBytes)
open Crypto.X86_64.FieldReplay (fetch loaded fetch_loaded)

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private theorem observed_field {op : Instr} (s : Cpu)
    (h : Crypto.P256.ModAdd.X86_64.LocalForm op) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s op = Crypto.Kzg.FrMul.X86_64.dataAccesses s op := by
  cases h with
  | scalar scalar =>
    obtain ⟨kind, eq⟩ := scalar
    unfold Crypto.Kzg.FrMul.X86_64.dataAccesses
    rw [eq]
    cases kind <;> rfl
  | select _ _ _ _ _ eq | selectRegister _ _ _ _ eq => subst op; rfl

end Discv5.Imported.Secp256k1ECDH.X86_64
