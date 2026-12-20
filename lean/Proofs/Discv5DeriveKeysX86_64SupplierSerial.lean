import Proofs.Discv5DeriveKeysX86_64Supplier

namespace Discv5.DeriveKeys.Supplier.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.Secp256k1.ECDH.X86_64
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] expected Crypto.Secp256k1.ECDH.derive initialKey

private theorem as_bytes (m : Arm64.Memory) (ptr : BitVec 64) (data : Vector UInt8 33)
    (read : ∀ j : Fin 33, m.read8 (ptr + BitVec.ofNat 64 j.val) = (data.get j).toBitVec) :
    secretAt m ptr = ⟨data.toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [secretAt,AES128GHASH.RV64.octets,List.toList_toArray]
  apply List.ext_getElem
  · simp
  · intro j hj _
    have small : j < 33 := by simpa using hj
    rw [List.getElem_map,List.getElem_range,read ⟨j,small⟩,Array.getElem_toList]
    rfl

theorem native_agrees {s t : Cpu} {i : Input} (r : NativeResult s t)
    (pk : initialKey s = i.publicKey) (sk : inputValue s = i.scalar) :
    t.regs.get .rax = BitVec.ofNat 64 (ecdhStatus i) ∧
    sharedPoint i = (if ecdhStatus i = 0 then some (secretAt (byteView t.mem) (s.regs.get .rdx)) else none) := by
  have h : expected s = Crypto.Secp256k1.ECDH.reference i.publicKey i.privateKey := by
    rw [expected,pk,sk,Crypto.Secp256k1.ECDH.reference,EthLib.Base.ByteOrder.ofBE_eq_foldl]
    rfl
  have ac := supplier_ecdh i
  rw [← h] at ac
  have eq : statusCode (expected s) = BitVec.ofNat 64 (ecdhStatus i) := by
    rw [← ac.status_eq]
    cases expected s <;> rfl
  refine ⟨r.status.trans eq,?_⟩
  rw [ac.agrees.1, ← ac.status_eq]
  have result := r.output
  unfold OutputMatches at result
  cases e : expected s with
  | invalidPeer | invalidScalar => rfl
  | shared data =>
    rw [e] at result
    rw [as_bytes (byteView t.mem) (s.regs.get .rdx) data result]
    rfl

end Discv5.DeriveKeys.Supplier.X86_64
