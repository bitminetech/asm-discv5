import ImportedProofs.Secp256k1Sign.WhoGenerated
import ImportedProofs.Secp256k1Sign.WhoPointARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Init.ARM64.KeyCall
open Discv5.Random.ARM64 (callerOutputRegion callerStackRegion)

set_option maxRecDepth 42000
set_option maxHeartbeats 3200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

open Crypto.Secp256k1.PublicKey.ARM64 (frame output)
open Discv5.SendMessage (Within)

theorem PointCall.generated {events} (h : PointCall l s i j u)
    (r : Return (target l s.pc .publicKey) u v (keyContext i) events)
    (valid : i.layout.Valid i.send) (stack : Within (frame u) i.layout.stack) :
    runDecoded (block l (.test .key)) v = v.setPC (s.pc + (if (publicKey (ephemeral i)).isSome then 112 else 556)) ∧
    Active s i j v ∧ Generated i u.mem v.mem (v.readReg64 .x0) := by
  have outcome := key_return l s.pc h.back r
  have area : Crypto.Secp256k1.PublicKey.ARM64.output u = pointArea i := by rw [Crypto.Secp256k1.PublicKey.ARM64.output,h.output]; rfl
  have generated : Generated i u.mem v.mem (v.readReg64 .x0) := by
    apply Generated.of_call outcome.1 h.output
    intro p seen off
    exact read8_of_cell p (r.frame p (fun hit => hit.elim (off_stack valid stack seen)
      (fun b => off (area ▸ b))))
  exact ⟨outcome.2,⟨r.stack.trans h.stack,r.live,(r.saved 2).trans h.slot,(r.saved 3).trans h.state,
    (r.saved 6).trans h.challenge,(r.saved 11).trans h.work⟩,generated⟩

end Discv5.OnWhoareyou.ARM64
