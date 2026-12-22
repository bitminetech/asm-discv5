import ImportedProofs.Secp256k1Sign.WhoSignKeepX86_64
import ImportedProofs.Secp256k1Sign.WhoOfferX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Copy.X86_64 (Observation Grants)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.X86_64 (Completed)
open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}
variable {g f : Grants}



open Discv5.SendMessage (offset_within)
open Crypto.Baseline (BorrowScope)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
variable {keys : SessionKeys}

structure AtSign (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (t u : Cpu) : Prop where
  before : AfterDerive s i j pt t
  derived : DeriveKeys.reference (derivation i j) = some keys
  ip : t.rip = s.rip + 189
  call : SigningCall l s i j pt u
  kept : Intact s i u
  prior : ∀ p, held i p → (byteView u.mem).read8 p = (byteView t.mem).read8 p

theorem AfterDerive.sign (h : AfterDerive s i j pt t)
    (good : DeriveKeys.reference (derivation i j) = some keys)
    (ok : canonical (target l s.rip .sign) = true) (apart : PushClear s i) :
    AtSign l s i j pt keys t (invokeSite l .sign t) := by
  have ip : t.rip = s.rip + 189 := by rw [h.pc,good];rfl
  obtain ⟨call,prior⟩ := h.active.sign ip h.data h.kept.valid h.wait ok apart
  exact ⟨h,good,ip,call,h.kept.invoke (plain_sign l) ip h.active.stack h.active.live ok,prior⟩

structure AfterSign (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (v : Cpu) : Prop where
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  derived : DeriveKeys.reference (derivation i j) = some keys
  kept : Intact s i v
  active : HeaderActive s i j v
  pc : v.rip = s.rip + if (IDSign.reference (signing i pt)).isOk then 231 else 593
  used : Consumed i (byteView v.mem)
  cert : ∀ sig, IDSign.reference (signing i pt) = .ok sig → Certified i pt keys sig (byteView v.mem)

theorem AtSign.result (h : AtSign l s i j pt keys t u) {rc}
    (signed : Signed i pt (byteView u.mem) (byteView v.mem) rc)
    (effect : Changes (held i) (byteView u.mem) (byteView v.mem) (signatureArea i).Contains) :
    Consumed i (byteView v.mem) ∧ ∀ sig, IDSign.reference (signing i pt) = .ok sig →
      Certified i pt keys sig (byteView v.mem) := by
  have b := h.before
  exact ⟨b.used.signed h.kept.valid (fun p hit off => (effect p hit off).trans (h.prior p hit)),
    fun _ ok => signed.certified h.kept.valid b.data b.used b.result h.derived ok h.prior effect⟩

theorem AfterSign.reject {err} (h : AfterSign s i j pt keys t)
    (bad : IDSign.reference (signing i pt) = .error err)
    (start : s.ms = none) (ret : canonical (IDVerify.X86_64.CallerABI.returnPC s) = true) :
    Stopped l s i .badSignature t := by
  have ip := h.pc
  rw [bad] at ip
  exact h.kept.reject h.active.toActive ip h.used h.wait (.signatureFailed h.key h.derived bad) start ret

end Discv5.OnWhoareyou.X86_64
