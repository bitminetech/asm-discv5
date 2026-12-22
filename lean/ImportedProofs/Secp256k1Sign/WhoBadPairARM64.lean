import ImportedProofs.Secp256k1Sign.WhoInvalidARM64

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



variable {ts : List RequestFind.ARM64.Access}


open Discv5.RecordBuild.ARM64 (RestoreGrant)

theorem AnswerEntry.invalid_pair
    (left : AnswerEntry l s i j sha copy calls) (right : AnswerEntry l u k j sha copy calls)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : ControlPublic i k)
    (bad : publicKey (ephemeral i) = none)
    (ret : RestoreGrant s) (ret' : RestoreGrant u)
    (back : s.readReg64 .lr = u.readReg64 .lr) :
    ∃ t x y T X Y ts xs tr, Checked l s i j sha copy calls t x y ts xs tr ∧
      Checked l u k j sha copy calls T X Y ts xs tr ∧
      Invalid l s i y ∧ Invalid l u k Y ∧ ts.length ≤ 3192 ∧ tr.length ≤ budget ∧
      badEvents l i s t x y = badEvents l k u T X Y := by
  obtain ⟨t,x,y,T,X,Y,ts,xs,tr,h,g',limit,bound,same,_⟩ := left.pair right pc sp pub
  have bad' : publicKey (ephemeral k) = none := by
    have eq := pub.drawn j left.wait
    rw [bad] at eq
    cases r : publicKey (ephemeral k) with
    | none => rfl
    | some _ => rw [r] at eq; contradiction
  have one := h.invalid left ret bad
  have two := g'.invalid right ret' bad'
  refine ⟨t,x,y,T,X,Y,ts,xs,tr,h,g',one,two,limit,bound,?_⟩
  rw [badEvents,badEvents,same,one.trace,two.trace,pc,sp,back]

end Discv5.OnWhoareyou.ARM64
