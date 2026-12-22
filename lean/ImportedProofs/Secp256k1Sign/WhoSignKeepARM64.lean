import ImportedProofs.Secp256k1Sign.WhoRejectARM64
import ImportedProofs.Secp256k1Sign.WhoCertified
import ImportedProofs.Secp256k1Sign.WhoQuietARM64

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

theorem Intact.sign {program} {scope : BorrowScope}
    (h : Intact s i u) (site : SigningCall l s i j pt u)
    (frame : ∀ q, scope.protected q → ¬(IDSign.ARM64.callScope program u).exclusive q →
      v.mem.cells q = u.mem.cells q)
    (sub : Within (IDSign.ARM64.stack u) i.layout.stack)
    (queue : ∀ q, i.layout.actions.Contains q → scope.protected q)
    (saved : ∀ b < 96, scope.protected (s.sp - 96 + BitVec.ofNat 64 b)) :
    Intact s i v := by
  have room := h.valid.room
  have area : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) h.valid.scratch.1 (by omega) (by decide)
  have output : IDSign.ARM64.output u = signatureArea i := by
    rw [IDSign.ARM64.output,site.args.output]
    rfl
  refine ⟨h.valid,h.free,h.queue.trans (site.actions h.valid sub queue frame),?_⟩
  intro b hb
  let q := s.sp - 96 + BitVec.ofNat 64 b
  have outside : ¬(IDSign.ARM64.output u).Contains q := by
    rw [output]
    exact fun hit => h.free b hb (.inr (area.2 _ hit))
  have stack : ¬(IDSign.ARM64.stack u).Contains q := by
    rw [IDSign.ARM64.stack,site.stack]
    exact below_saved (s.sp - 96) 2320 b (by omega)
  exact (frame q (saved b hb) (fun hit => hit.elim stack outside)).trans (h.saved b hb)

end Discv5.OnWhoareyou.ARM64
