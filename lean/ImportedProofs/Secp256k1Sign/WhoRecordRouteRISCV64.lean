import ImportedProofs.Secp256k1Sign.WhoRecordPathRISCV64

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


variable {P : WirePlan}

theorem RecordChoice.attach (x : RecordChoice r.initial i j.val pt keys sig s)
    (y : RecordChoice d.initial k j.val qt keys' sig' t)
    (live : Running r m s) (live' : Running d m' t)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : RecordAccess r P c a i j pt keys sig code s m)
    (right : RecordAccess d P e b k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d) :
    ∃ A B U V tr, RecordPath r P c i j pt keys sig s m A U tr ∧
      RecordPath d P e k j qt keys' sig' t m' B V tr ∧
      recordObservations r i s = recordObservations d k t := by
  have ep := (h.send pub).toEncoderPublic
  cases age : older i with
  | false =>
    have no := ep.age.symm.trans age
    refine ⟨s,t,m,m',[],⟨x,live,fun _ => ⟨rfl,rfl,rfl⟩,?_,by decide,live,x.skip age⟩,
      ⟨y,live',fun _ => ⟨rfl,rfl,rfl⟩,?_,by decide,live',y.skip no⟩,?_⟩
    · simp [age]
    · simp [no]
    · simp [recordObservations,age,no]
  | true =>
    have yes := ep.age.symm.trans age
    obtain ⟨z,first⟩ := x.enter live h.valid age (left.free age) (left.permission age)
    obtain ⟨z',second⟩ := y.enter live' g.valid yes (right.free yes) (right.permission yes)
    obtain ⟨A,B,tr,one,two,limit,events⟩ :=
      first.pair second (left.entry first) (right.entry second) common pub.toSearchPublic (ep.length age)
    refine ⟨_,_,A,B,tr,⟨x,live,?_,fun _ => ⟨z,first,left.entry first,one,rfl⟩,limit,one.live,one.ready⟩,
      ⟨y,live',?_,fun _ => ⟨z',second,right.entry second,two,rfl⟩,limit,two.live,two.ready⟩,?_⟩
    · simp [age]
    · simp [yes]
    · simpa only [recordObservations,age,yes,if_true] using events

end Discv5.OnWhoareyou.RISCV64
