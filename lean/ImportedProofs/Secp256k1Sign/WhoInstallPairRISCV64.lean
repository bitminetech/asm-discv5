import ImportedProofs.Secp256k1Sign.WhoInstallRunRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {D : DrawPlan}

theorem PutStart.transmit (x : PutStart r D.wire.place c i j.val pt keys sig s m)
    (y : PutStart d D.wire.place e k j.val qt keys' sig' t m')
    (h : DeliveryInput i j pt keys sig code) (h' : DeliveryInput k j qt keys' sig' code)
    (left : InstallAccess r D c a i j pt keys sig code s m)
    (right : InstallAccess d D e b k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation D.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) D.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, InstallRun r D c a i j pt keys sig code s m X ∧
      InstallRun d D e b k j qt keys' sig' code t m' Y ∧
      X.observations r D a i j pt keys sig s =
        Y.observations d D b k j qt keys' sig' t ∧
      X.rest.rest.rest.releases Y.rest.rest.rest D.wire i k j keys keys' code := by
  have cache := (h.send pub).toEncoderPublic.cache
  obtain ⟨A,B,tr,run,run',first,second,limit⟩ := x.pair y common cache
  have lp : InstalledPath r D c a i j pt keys sig s m A tr := ⟨x,run,first,limit⟩
  have rp : InstalledPath d D e b k j qt keys' sig' t m' B tr := ⟨y,run',second,limit⟩
  obtain ⟨U,iv⟩ := first.iv left.free (left.write lp)
  obtain ⟨V,iv'⟩ := second.iv right.free (right.write rp)
  obtain ⟨start,li⟩ := iv.ready h.valid x.offer left.free left.space left.maps (left.entry lp iv)
  obtain ⟨next,ri⟩ := iv'.ready h'.valid y.offer right.free right.space right.maps (right.entry rp iv')
  have events := first.iv_events second common cache
  obtain ⟨X,Y,ran,ran',same,released⟩ := start.transmit next li ri h h'
    (left.sender lp iv) (right.sender rp iv') pub common one two tick tick'
  refine ⟨⟨A,U,tr,X⟩,⟨B,V,tr,Y⟩,⟨lp,iv,ran⟩,⟨rp,iv',ran'⟩,?_,released⟩
  simp only [InstallStates.observations]
  exact Prod.ext (Eq.refl tr) (Prod.ext events same)

end Discv5.OnWhoareyou.RISCV64
