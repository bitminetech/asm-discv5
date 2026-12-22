import ImportedProofs.Secp256k1Sign.WhoDerivedRunX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

variable {H : AuthPlan}

theorem AfterDerive.complete (x : AfterDerive s i j.val pt t)
    (y : AfterDerive u k j.val qt v)
    (h : Conditions i code) (g : Conditions k code)
    (left : DerivedAccess l H s i j pt code t)
    (right : DerivedAccess l H u k j qt code v)
    (le re : SignSchedule H)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, DerivedRun l H s i j pt code t X ∧
      DerivedRun l H u k j qt code v Y ∧
      derivedEvents l i j pt t X =
        derivedEvents l k j qt v Y ∧
      DerivedReleases l i k j code X Y := by
  have status := pub.derived j.val x.wait (by rw [x.key]; rfl)
  cases first : DeriveKeys.reference (derivation i j.val) <;>
    cases second : DeriveKeys.reference (derivation k j.val) <;>
    try solve | simp [first,second] at status
  · have stop := x.reject (l := l) first left.ret.live left.ret.back
    have stop' := y.reject (l := l) second right.ret.live right.ret.back
    refine ⟨none,none,⟨x,stop⟩,⟨y,stop'⟩,?_,True.intro⟩
    rw [derivedEvents,derivedEvents,stop.trace,stop'.trace,badExit,badExit,pc,sp]
    rfl
  · rename_i keys keys'
    obtain ⟨A,B,X,Y,ran,ran',same,released⟩ :=
      x.authenticate y first second h g (left.sign first) (right.sign second)
        le re pub pc sp one two tick tick'
    refine ⟨some (keys,A,X),some (keys',B,Y),⟨x,ran⟩,⟨y,ran'⟩,?_,released⟩
    exact Prod.ext rfl (congrArg some same)

end Discv5.OnWhoareyou.X86_64
