import ImportedProofs.Secp256k1Sign.WhoPreparedX86_64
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


theorem Intact.derive (h : Intact s i u) (site : DeriveCall l s i j u)
    (w : waiting i = some j) (run : Completed u v)
    (sub : Within (DeriveKeys.X86_64.stack u) i.layout.stack) : Intact s i v := by
  have cells := run.outcome
  rw [site.ptr] at cells
  have a := loan h.valid w
  refine ⟨h.valid,h.free,h.actions,h.queue.trans (site.actions a run h.valid sub),?_⟩
  intro b hb
  let q := savedBase s + BitVec.ofNat 64 b
  have outside : ¬(keyBuffers i j).output.Contains q :=
    fun hit => h.free b hb (.inr (a.keys.2 q hit))
  have stack : ¬(DeriveKeys.X86_64.stack u).Contains q := by
    rw [DeriveKeys.X86_64.stack,DeriveKeys.X86_64.frameSP,show u.regs.get .rsp = _ from site.stack,BitVec.sub_sub]
    have addr : q = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
      change s.regs.rsp - 48#64 + _ = _
      rw [BitVec.ofNat_add]
      bv_omega
    rw [addr]
    simp only [Crypto.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have same := cells.outside q stack (fun _ => outside)
  exact (Crypto.ARM64.Imported.read8_of_cell q same).trans (h.saved b hb)

end Discv5.OnWhoareyou.X86_64
