import ImportedProofs.Secp256k1Sign.WhoDerivedRunARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (Peer)

variable {H : AuthPlan}

theorem AfterDerive.complete (x : AfterDerive s i j.val pt t)
    (y : AfterDerive u k j.val qt v)
    (h : Conditions i code) (g : Conditions k code)
    (left : DerivedAccess l H s i j pt code t)
    (right : DerivedAccess l H u k j qt code v)
    (le re : SignSchedule)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, DerivedRun l H s i j pt code t X ∧
      DerivedRun l H u k j qt code v Y ∧
      derivedEvents l H i j pt t X =
        derivedEvents l H k j qt v Y ∧
      DerivedReleases l i k j code X Y := by
  have status := pub.derived j.val x.wait (by rw [x.key]; rfl)
  cases first : DeriveKeys.reference (derivation i j.val) <;>
    cases second : DeriveKeys.reference (derivation k j.val) <;>
    try solve | simp [first,second] at status
  · have stop := x.reject (l := l) first left.ret.restore
    have stop' := y.reject (l := l) second right.ret.restore
    refine ⟨none,none,⟨x,stop⟩,⟨y,stop'⟩,?_,True.intro⟩
    rw [derivedEvents,derivedEvents,stop.trace,stop'.trace,pc,sp,lr]
    rfl
  · rename_i keys keys'
    obtain ⟨A,B,X,Y,ran,ran',same,released⟩ :=
      x.authenticate y first second h g (left.sign first) (right.sign second)
        le re pub pc sp lr one two tick tick'
    refine ⟨some (keys,A,X),some (keys',B,Y),⟨x,ran⟩,⟨y,ran'⟩,?_,released⟩
    exact Prod.ext rfl (congrArg some same)

end Discv5.OnWhoareyou.ARM64
