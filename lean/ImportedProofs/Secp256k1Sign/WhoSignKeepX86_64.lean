import ImportedProofs.Secp256k1Sign.WhoRejectX86_64
import ImportedProofs.Secp256k1Sign.WhoCertified
import ImportedProofs.Secp256k1Sign.WhoQuietX86_64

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

theorem Intact.sign {scope : BorrowScope}
    (h : Intact s i u) (site : SigningCall l s i j pt u)
    (run : IDSign.X86_64.Post scope u v)
    (sub : Within (IDSign.X86_64.stack u) i.layout.stack)
    (queue : ∀ q, i.layout.actions.Contains q → scope.protected q)
    (saved : ∀ b < 56, scope.protected (savedBase s + BitVec.ofNat 64 b)) :
    Intact s i v := by
  have room := h.valid.room
  have area : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) h.valid.scratch.1 (by omega) (by decide)
  have output : IDSign.X86_64.output u = signatureArea i := by
    rw [IDSign.X86_64.output,site.args.output]
    rfl
  refine ⟨h.valid,h.free,h.actions,h.queue.trans (site.actions run h.valid sub queue),?_⟩
  intro b hb
  let q := savedBase s + BitVec.ofNat 64 b
  have outside : ¬(IDSign.X86_64.output u).Contains q := by
    rw [output]
    exact fun hit => h.free b hb (.inr (area.2 _ hit))
  have stack : ¬(IDSign.X86_64.stack u).Contains q := by
    rw [IDSign.X86_64.stack,show u.regs.get .rsp = _ from site.stack]
    have addr : q = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
      change s.regs.rsp - 48#64 + _ = _
      rw [BitVec.ofNat_add]
      bv_omega
    rw [addr]
    exact below_saved (s.regs.rsp - 64) 2240 (16+b) (by omega)
  have same := run.frame q (saved b hb) stack outside
  exact same.trans (h.saved b hb)

end Discv5.OnWhoareyou.X86_64
