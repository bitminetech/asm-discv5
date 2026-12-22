import ImportedProofs.Secp256k1Sign.WhoRetainARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Secp256k1.PublicKey.ARM64 (frame)
open Discv5.SendMessage (Within)
open Discv5.Init.ARM64.KeyCall (Return budget)
open Discv5.Random.ARM64 (BranchWords callerStackRegion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 42000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : State} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha copy : BitVec 64} {calls : BranchWords} {tr xs : List InstructionObservation}

open PacketEncode (SameBytes)

theorem ScalarStart.actions (h : ScalarStart l s i j sha copy calls u)
    (run : Sampled l s i j sha copy calls u x y xs tr) :
    SameBytes u.mem y.mem i.layout.actions := by
  obtain ⟨draw,call,key,_⟩ := run
  have first := draw_actions (site := .key) h.site.source h.site.dest h.grant draw.1 h.valid h.stack
  have second := call.actions key h.valid (h.next _ _ draw).2
  rw [(h.point draw).2] at second
  exact first.trans second

end Discv5.OnWhoareyou.ARM64
