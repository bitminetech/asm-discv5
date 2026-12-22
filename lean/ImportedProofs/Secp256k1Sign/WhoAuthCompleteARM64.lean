import ImportedProofs.Secp256k1Sign.WhoAuthRunARM64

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

structure SignSchedule where
  environment : ∀ scope, BorrowEnvironment scope (fun _ => True)
  fpcr : BitVec 32
  tick : Nat

theorem AfterDerive.authenticate (x : AfterDerive s i j.val pt t)
    (y : AfterDerive u k j.val qt v)
    (derived : DeriveKeys.reference (derivation i j.val) = some keys)
    (derived' : DeriveKeys.reference (derivation k j.val) = some keys')
    (h : Conditions i code) (g : Conditions k code)
    (left : AuthAccess l H s i j pt keys code t)
    (right : AuthAccess l H u k j qt keys' code v)
    (le re : SignSchedule)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ A B X Y, AuthRun l H s i j pt keys code t A X ∧
      AuthRun l H u k j qt keys' code v B Y ∧
      A.observations l H i j pt keys t X =
        B.observations l H k j qt keys' v Y ∧
      SignatureReleases l i k j keys keys' code X Y := by
  obtain ⟨p,a,grant⟩ := left.host
  obtain ⟨q,b,grant'⟩ := right.host
  have first := x.sign derived l
  have second := y.sign derived' l
  obtain ⟨pre,body,post,A,B,C,D,E,F,run,run',ret,ret',keep,keep',afterA,afterB,site,checked,_⟩ :=
    first.pair second grant.1 grant'.1 pc sp pub.toSigningPublic (le.environment p) (re.environment q)
      le.fpcr re.fpcr le.tick re.tick
  let U : AuthStates := ⟨pre,body,post,A,C,E⟩
  let V : AuthStates := ⟨pre,body,post,B,D,F⟩
  have lp : AuthPath l H s i j pt keys t U :=
    ⟨x,derived,first,⟨p,a,le.environment p,le.tick,grant,run,keep⟩,ret,afterA⟩
  have rp : AuthPath l H u k j qt keys' v V :=
    ⟨y,derived',second,⟨q,b,re.environment q,re.tick,grant',run',keep'⟩,ret',afterB⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ := lp.result.complete rp.result h g
    (left.next lp) (right.next rp) pub pc sp lr one two tick tick'
  refine ⟨U,V,X,Y,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [AuthStates.observations,U,V]
  exact Prod.ext site (Prod.ext rfl (Prod.ext checked same))

end Discv5.OnWhoareyou.ARM64
