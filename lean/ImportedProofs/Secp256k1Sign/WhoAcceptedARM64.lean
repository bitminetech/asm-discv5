import ImportedProofs.Secp256k1Sign.WhoBadPairARM64
import ImportedProofs.Secp256k1Sign.WhoQuietARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}



structure IdentityAccess (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (v : State) : Prop where
  grant : Entry (invokeSite l .copyLocal v)
  further : ∀ x xs, FirstID l s i j v x xs → Entry (invokeSite l .copyRemote x)

structure Accepted (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (v : State) : Prop where
  key : publicKey (ephemeral i) = some pt
  active : Active s i j v
  pos : v.pc = s.pc + 112
  valid : i.layout.Valid i.send
  wait : waiting i = some j
  inputs : Ready i j pt v.mem
  used : Consumed i v.mem
  queue : PacketEncode.SameBytes i.mem v.mem i.layout.actions
  saved : SavedCells s v

theorem Accepted.start (h : Accepted l s i j pt v) (a : IdentityAccess l s i j v) :
    IdentityStart l s i j pt v :=
  ⟨h.active,h.pos,h.valid,h.wait,h.inputs,h.used,a.grant,a.further⟩

theorem Checked.accept {sha copy calls ts ds tr}
    (h : Checked l s i j sha copy calls t x y ts ds tr)
    (o : AnswerEntry l s i j sha copy calls)
    (ok : publicKey (ephemeral i) = some pt) :
    Accepted l s i j pt (testedKey l y) := by
  obtain ⟨test,active,selected⟩ := h.sampled.2.2.2
  have ready := (selected.2.1 pt ok).2
  have step : testedKey l y = y.setPC (s.pc + 112) := by rw [testedKey,test,ok];rfl
  rw [step]
  have next : Active s i j (y.setPC (s.pc + 112)) :=
    ⟨active.stack,active.live,active.slot,active.state,active.challenge,active.work⟩
  exact ⟨ok,next,rfl,h.start.valid,o.wait,ready,selected.1,h.actions,h.cells o⟩

end Discv5.OnWhoareyou.ARM64
