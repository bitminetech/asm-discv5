import Proofs.Discv5DeriveKeysSupplier
import Proofs.Discv5DeriveKeysRISCV64Frame
import Proofs.Secp256k1ECDH.RISCVEqual

namespace Discv5.DeriveKeys.Supplier.RISCV64
open Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Baseline (CallAccess)
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
attribute [local irreducible] nativeResult Crypto.Secp256k1.ECDH.derive
variable {base : BitVec 64}

structure Answer (c : SailCall base) (i : Input) (out : Crypto.RISCV64.CPU) : Prop where
  execution : Result c out
  answer : ∃ rc secret, ECDH i rc secret ∧ out.reg 10#5 = BitVec.ofNat 64 rc ∧
    (secret = none → ∀ p, (Crypto.Secp256k1.ECDH.RISCV64.output c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ b, secret = some b → b.size = 33 ∧ ∀ j : Fin 33,
      out.mem.read8 ((c.cpu.reg 12#5) + BitVec.ofNat 64 j.val) = ((b.data[j.val]?).getD 0).toBitVec)

theorem answer {c : SailCall base} {i : Input} {out : Crypto.RISCV64.CPU}
    (pk : initialKey c.cpu = i.publicKey)
    (sk : inputValue c.cpu = i.scalar) (run : Result c out) :
    Answer c i out := by
  have h : nativeResult c.cpu = Crypto.Secp256k1.ECDH.reference i.publicKey i.privateKey := by
    rw [nativeResult,pk,sk,Crypto.Secp256k1.ECDH.reference,EthLib.Base.ByteOrder.ofBE_eq_foldl]
    rfl
  have ac := supplier_ecdh i
  rw [← h] at ac
  have result := run.output
  unfold OutputMatches at result
  refine ⟨run, _, _, ac, run.status.trans ?_, ?_, ?_⟩
  · cases nativeResult c.cpu <;> rfl
  · cases e : nativeResult c.cpu with
    | invalidPeer | invalidScalar => rw [e] at result; exact fun _ => result
    | shared _ => intro nh; cases nh
  · intro b eq
    cases e : nativeResult c.cpu with
    | invalidPeer | invalidScalar => rw [e] at eq; cases eq
    | shared bytes =>
      rw [e] at eq result
      cases eq
      refine ⟨bytes.size_toArray, fun j => ?_⟩
      rw [result,Array.getElem?_eq_getElem (by simp)]
      rfl

open Discv5.DeriveKeys.RISCV64 (AtECDH Layout inputs LinkLayout)

theorem arguments {layout : LinkLayout} {s u} (atCall : AtECDH layout s u)
    (layoutOk : Layout s) :
    initialKey u = (inputs s).publicKey ∧ inputValue u = (inputs s).scalar := by
  have keys := atCall.keys layoutOk
  constructor
  · apply Vector.toList_inj.mp
    simpa only [initialKey, Crypto.Secp256k1.LiftX.bytesAt, Vector.toList,
      List.toList_toArray] using keys.publicKey
  · rw [inputValue, ← Crypto.Kzg.FrFromDigest.digest_words_value]
    exact scalar_octets keys.privateKey

theorem invoke (c : SailCall base) (env : ContractEnvironment c) (i : Input)
    (pk : initialKey c.cpu = i.publicKey)
    (sk : inputValue c.cpu = i.scalar) :
    ∃ out events, specification.scheduled c env events out ∧
      events.length ≤ specification.stepBound c ∧ Answer c i out ∧
      ∀ event ∈ events, ∀ access ∈ specification.accesses event,
        CallAccess (specification.scope c) access := by
  have complete : specification.Complete := secp256k1_ecdh.equal.referenceAndSafety
  obtain ⟨out,events,scheduled,bound,post,owned⟩ := complete c env
  exact ⟨out,events,scheduled,bound,answer pk sk post,owned⟩

theorem entered {layout : LinkLayout} {s} (c : SailCall base) (env : ContractEnvironment c)
    (atCall : AtECDH layout s c.cpu) (layoutOk : Layout s) :
    ∃ out events, specification.scheduled c env events out ∧
      events.length ≤ specification.stepBound c ∧ Answer c (inputs s) out ∧
      ∀ event ∈ events, ∀ access ∈ specification.accesses event,
        CallAccess (specification.scope c) access := by
  obtain ⟨pk,sk⟩ := arguments atCall layoutOk
  exact invoke c env (inputs s) pk sk

end Discv5.DeriveKeys.Supplier.RISCV64
