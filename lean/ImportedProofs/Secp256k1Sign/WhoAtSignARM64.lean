import ImportedProofs.Secp256k1Sign.WhoSignKeepARM64
import ImportedProofs.Secp256k1Sign.WhoOfferARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64 (Observation)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.ARM64 (Completed)
open Crypto.ARM64.Imported

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}




open Discv5.SendMessage (offset_within)
open Crypto.Baseline (BorrowScope)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
variable {keys : SessionKeys}

structure AtSign (l : LinkLayout) (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (t u : State) : Prop where
  before : AfterDerive s i j pt t
  derived : DeriveKeys.reference (derivation i j) = some keys
  ip : t.pc = s.pc + 184
  call : SigningCall l s i j pt u
  kept : Intact s i u
  prior : ∀ p, held i p → u.mem.read8 p = t.mem.read8 p

theorem AfterDerive.sign (h : AfterDerive s i j pt t)
    (good : DeriveKeys.reference (derivation i j) = some keys)
    (l : LinkLayout) :
    AtSign l s i j pt keys t (invokeSite l .sign t) := by
  have ip : t.pc = s.pc + 184 := by rw [h.pc,good];rfl
  obtain ⟨call,mem⟩ := h.active.sign ip h.data l
  exact ⟨h,good,ip,call,h.kept.invoke (plain_sign l) ip,fun p _ => congrArg (·.read8 p) mem⟩

structure AfterSign (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (v : State) : Prop where
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  derived : DeriveKeys.reference (derivation i j) = some keys
  kept : Intact s i v
  active : HeaderActive s i j v
  pc : v.pc = s.pc + if (IDSign.reference (signing i pt)).isOk then 224 else 556
  used : Consumed i v.mem
  cert : ∀ sig, IDSign.reference (signing i pt) = .ok sig → Certified i pt keys sig v.mem

theorem AtSign.result (h : AtSign l s i j pt keys t u) {rc}
    (signed : Signed i pt u.mem v.mem rc)
    (effect : Changes (held i) u.mem v.mem (signatureArea i).Contains) :
    Consumed i v.mem ∧ ∀ sig, IDSign.reference (signing i pt) = .ok sig →
      Certified i pt keys sig v.mem := by
  have b := h.before
  exact ⟨b.used.signed h.kept.valid (fun p hit off => (effect p hit off).trans (h.prior p hit)),
    fun _ ok => signed.certified h.kept.valid b.data b.used b.result h.derived ok h.prior effect⟩

theorem AfterSign.reject {err} (h : AfterSign s i j pt keys t)
    (bad : IDSign.reference (signing i pt) = .error err)
    (ret : RecordBuild.ARM64.RestoreGrant s) :
    Stopped l s i .badSignature t := by
  have ip := h.pc
  rw [bad] at ip
  exact h.kept.reject h.active.toActive ip h.used h.wait (.signatureFailed h.key h.derived bad) ret

end Discv5.OnWhoareyou.ARM64
