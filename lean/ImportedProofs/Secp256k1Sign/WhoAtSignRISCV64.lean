import ImportedProofs.Secp256k1Sign.WhoSignKeepRISCV64
import ImportedProofs.Secp256k1Sign.WhoOfferRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.RISCV64 (Completed)
variable {v : CPU} {l : LinkLayout}


open Discv5.SendMessage (offset_within)
open Discv5.IDSign.RISCV64 (Invocation)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference
variable {keys : SessionKeys}

structure AtSign (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (t u : CPU) : Prop where
  before : AfterDerive s i j pt t
  derived : DeriveKeys.reference (derivation i j) = some keys
  ip : t.pc = s.pc + 186
  call : SigningCall l s i j pt u
  kept : Intact s i u
  prior : ∀ p, held i p → u.mem.read8 p = t.mem.read8 p

theorem AfterDerive.sign (h : AfterDerive r.initial i j pt t)
    (good : DeriveKeys.reference (derivation i j) = some keys)
    (live : Running r m t) :
    ∃ n, Invoked r 60 .sign .sign t m n ∧
      AtSign r.link r.initial i j pt keys t (invoke r .sign .sign t) := by
  have ip : t.pc = r.initial.pc + 186 := by rw [h.pc,good];rfl
  obtain ⟨n,run⟩ := live.invoke 60 plain_sign ip
  obtain ⟨_,call,mem⟩ := h.active.sign ip h.data r.link
  have same : (invoke r .sign .sign t).mem = t.mem := mem
  exact ⟨n,run,h,good,ip,call,h.kept.change same,fun p _ => congrArg (·.read8 p) same⟩

structure AfterSign (s : CPU) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (v : CPU) : Prop where
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  derived : DeriveKeys.reference (derivation i j) = some keys
  kept : Intact s i v
  active : HeaderActive s i j v
  pc : v.pc = s.pc + if (IDSign.reference (signing i pt)).isOk then 218 else 510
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

theorem AfterSign.reject {err} (h : AfterSign r.initial i j pt keys t)
    (bad : IDSign.reference (signing i pt) = .error err)
    (live : Running r m t) (ret : ExitAccess r)
    (even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1) :
    ∃ n, Stopped r 70 i .badSignature t m n := by
  have ip := h.pc
  rw [bad] at ip
  exact h.kept.reject h.active.toActive ip h.used h.wait (.signatureFailed h.key h.derived bad) live ret even

end Discv5.OnWhoareyou.RISCV64
