import ImportedProofs.Secp256k1Sign.WhoPreparedARM64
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



theorem Intact.derive (h : Intact s i u) (site : DeriveCall l s i j u)
    (w : waiting i = some j) (run : Completed u v)
    (sub : Within (DeriveKeys.ARM64.stack u) i.layout.stack) : Intact s i v := by
  have cells := run.outcome
  rw [site.ptr] at cells
  have a := loan h.valid w
  refine ⟨h.valid,h.free,h.queue.trans (site.actions a run h.valid sub),?_⟩
  intro b hb
  let q := s.sp - 96 + BitVec.ofNat 64 b
  have outside : ¬(keyBuffers i j).output.Contains q :=
    fun hit => h.free b hb (.inr (a.keys.2 q hit))
  have stack : ¬(DeriveKeys.ARM64.stack u).Contains q := by
    rw [DeriveKeys.ARM64.stack,DeriveKeys.ARM64.frameSP,site.stack,BitVec.sub_sub]
    exact below_saved (s.sp - 96) 2160 b (by omega)
  have same := cells.outside q stack (fun _ => outside)
  exact same.trans (h.saved b hb)

end Discv5.OnWhoareyou.ARM64
