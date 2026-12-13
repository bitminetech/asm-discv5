import ImportedProofs.Secp256k1PointAdd.RISCV64.Replay
import Proofs.ModularAdd.RISCVAccess
import Proofs.ModularSub.RISCVAccess
import Proofs.P256ModMul.RISCVGrants
import Proofs.P256ModMul.RISCVTrace

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64 (SameAddresses)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations)

private theorem grants_aes (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU)
    (grant : Crypto.AES128CTR.RISCV64.DataGrants ops s) : DataGrants (ops.map .core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op rest ih => exact ⟨grant.1, ih _ grant.2⟩

private theorem grants_poly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (grant : Crypto.Poly1305.RISCV64.DataGrants ops s) :
    DataGrants (ops.map fun op => .core (.core op)) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op rest ih => exact ⟨grant.1, ih _ grant.2⟩

theorem child_data (op : Operation) (s : CPU)
    (grant : Crypto.P256.ModMul.RISCV64.CallGrants s) : DataGrants (childCode op) s := by
  let field : Crypto.P256.ModAdd.RISCV64.CallGrants s :=
    ⟨grant.left, grant.right, fun off aligned fit => grant.table off aligned (by omega), grant.result⟩
  cases op with
  | add => exact grants_aes _ _ (Crypto.P256.ModAdd.RISCV64.call_grants field)
  | sub => exact grants_aes _ _ (Crypto.P256.ModSub.RISCV64.call_grants field)
  | mul => exact grants_poly _ _ (Crypto.P256.ModMul.RISCV64.call_grants s grant)

theorem child_replay {base : Addr} {s : CPU} (op : Operation)
    (loaded : Loaded (familyAt base) s.mem) (pc : s.pc = imageAddress base (.child op))
    (code : CodeGrants (imageBytes (.child op)) (imageAddress base (.child op)) s)
    (grant : Crypto.P256.ModMul.RISCV64.CallGrants s) :
    Replay (familyAt base) s (observations (childCode op) s) (execute (childCode op) s) := by
  apply fragment_replay (child_checked op) _ loaded code (child_data op s grant)
  change s.pc = imageAddress base (.child op) + 0#64
  simpa only [BitVec.add_zero] using pc

private theorem events_aes (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    observations (ops.map Op.core) s = Crypto.AES128CTR.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

private theorem events_poly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map fun op => Op.core (.core op)) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

theorem child_public {s t : CPU} (op : Operation) (same : SameAddresses s t) :
    observations (childCode op) s = observations (childCode op) t := by
  cases op with
  | add =>
    simp only [childCode, events_aes]
    exact Crypto.P256.ModAdd.RISCV64.public_trace same
  | sub =>
    simp only [childCode, events_aes]
    exact Crypto.P256.ModSub.RISCV64.public_trace same
  | mul =>
    simp only [childCode, events_poly]
    apply Crypto.P256.ModMul.RISCV64.public_trace
    refine ⟨same.pc, ?_⟩
    intro r hit
    simp only [Crypto.P256.ModMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [same.link, same.stack, same.result, same.left, same.right, same.modulus]

end Discv5.Imported.Secp256k1PointAdd.RISCV64
