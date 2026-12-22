import ImportedProofs.Secp256k1Sign.WhoAuthRunX86_64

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

structure SignSchedule (H : AuthPlan) where
  environment : ∀ c : IDSign.X86_64.Invocation H.program H.base, c.Environment
  tick : Nat

theorem AfterDerive.authenticate (x : AfterDerive s i j.val pt t)
    (y : AfterDerive u k j.val qt v)
    (derived : DeriveKeys.reference (derivation i j.val) = some keys)
    (derived' : DeriveKeys.reference (derivation k j.val) = some keys')
    (h : Conditions i code) (g : Conditions k code)
    (left : AuthAccess l H s i j pt keys code t)
    (right : AuthAccess l H u k j qt keys' code v)
    (le re : SignSchedule H)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ A B X Y, AuthRun l H s i j pt keys code t A X ∧
      AuthRun l H u k j qt keys' code v B Y ∧
      A.observations l i j pt keys t X =
        B.observations l k j qt keys' v Y ∧
      SignatureReleases l i k j keys keys' code X Y := by
  obtain ⟨c,eq,grant⟩ := left.host
  obtain ⟨d,eq',grant'⟩ := right.host
  have first := x.sign derived left.ok left.clear
  have second := y.sign derived' right.ok right.clear
  have a := first
  have b := second
  rw [← eq] at a
  rw [← eq'] at b
  obtain ⟨A,B,tr,run,run',platform,platform',ret,ret',afterA,afterB,site,checked,_⟩ :=
    AtSign.pair (c := c) (d := d) a b grant.1 grant'.1 pc sp pub.toSigningPublic
      (le.environment c) (re.environment d) le.tick re.tick
  let U : AuthStates := ⟨tr,A⟩
  let V : AuthStates := ⟨tr,B⟩
  have lp : AuthPath l H s i j pt keys t U :=
    ⟨x,derived,first,⟨c,le.environment c,le.tick,eq,grant,run,platform,ret⟩,
      by rw [← eq]; exact run.1.bounded,afterA⟩
  have rp : AuthPath l H u k j qt keys' v V :=
    ⟨y,derived',second,⟨d,re.environment d,re.tick,eq',grant',run',platform',ret'⟩,
      by rw [← eq']; exact run'.1.bounded,afterB⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ := lp.result.complete rp.result h g
    (left.next lp) (right.next rp) pub pc sp one two tick tick'
  refine ⟨U,V,X,Y,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [AuthStates.observations,U,V]
  exact Prod.ext site (Prod.ext rfl (Prod.ext checked same))

end Discv5.OnWhoareyou.X86_64
