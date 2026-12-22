import ImportedProofs.Secp256k1Sign.WhoKdfFrameARM64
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



open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {layout : DeriveKeys.ARM64.LinkLayout} {scope peer : BorrowScope}
  {ev : List InstructionObservation}

def derivedState (l : LinkLayout) (v : State) := runDecoded (block l (.test .derived)) v


structure AfterDerive (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33) (u : State) : Prop where
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  kept : Intact s i u
  active : Active s i j u
  pc : u.pc = s.pc + if (DeriveKeys.reference (derivation i j)).isSome then 184 else 556
  used : Consumed i u.mem
  result : Derived i j u.mem (u.readReg64 .x0)
  data : SignData i j pt u.mem

structure KdfAccess (layout : DeriveKeys.ARM64.LinkLayout) (scope : BorrowScope)
    (i : Input) (u : State) : Prop where
  entry : Derive.Entry layout scope u
  stack : Within (DeriveKeys.ARM64.stack u) i.layout.stack

theorem AtDerive.advance {z : State}
    (h : AtDerive l s i j pt u x y xs ys)
    (access : KdfAccess layout scope i (invokeSite l .derive y))
    (run : Derive.Returned layout scope i j (invokeSite l .derive y) z ev) :
    AfterDerive s i j pt (derivedState l z) := by
  have call := h.copies.derive
  have w := h.accepted.wait
  obtain ⟨active,_,used,res,data⟩ := call.leave h.copies.bytes run.result h.kept.valid access.stack
  have kept := h.kept.derive call w run.result access.stack
  have test := Derive.branch run l s.pc call.back
  rw [derivedState,test]
  exact ⟨h.accepted.key,w,⟨kept.valid,kept.free,kept.queue,kept.saved⟩,
    ⟨active.stack,active.live,active.slot,active.state,active.challenge,active.work⟩,rfl,used,res,data⟩

theorem AtDerive.pair {X Y : State}
    (h : AtDerive l s i j pt u x y xs ys) (h' : AtDerive l t k j qt v X Y xs ys)
    (left : KdfAccess layout scope i (invokeSite l .derive y))
    (right : KdfAccess layout peer k (invokeSite l .derive Y))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : HandshakePublic i k)
    :
    ∃ ev z w, Derive.Returned layout scope i j (invokeSite l .derive y) z ev ∧
      Derive.Returned layout peer k j (invokeSite l .derive Y) w ev ∧
      AfterDerive s i j pt (derivedState l z) ∧ AfterDerive t k j qt (derivedState l w) ∧
      ev.length ≤ DeriveKeys.ARM64.limit := by
  have a := h.copies
  have b := h'.copies
  obtain ⟨ev,z,w,one,two,bound⟩ := Derive.pair left.entry right.entry
    (a.derive.args a.bytes) (b.derive.args b.bytes) (a.derive.together b.derive pc sp)
    pub h.accepted.wait (by rw [h.accepted.key];rfl)
  exact ⟨ev,z,w,one,two,h.advance left one,h'.advance right two,bound⟩

end Discv5.OnWhoareyou.ARM64
