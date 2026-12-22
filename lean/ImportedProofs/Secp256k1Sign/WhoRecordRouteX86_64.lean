import ImportedProofs.Secp256k1Sign.WhoRecordPathX86_64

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


variable {P : WirePlan}

theorem RecordChoice.attach (x : RecordChoice s i j.val pt keys sig t)
    (y : RecordChoice u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : RecordAccess l P s i j pt keys sig code t)
    (right : RecordAccess l P u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) :
    ∃ A B tr, RecordPath l P.copy s i j pt keys sig t A tr ∧
      RecordPath l P.copy u k j qt keys' sig' v B tr ∧
      recordObservations l i t = recordObservations l k v := by
  have ep := (h.send pub).toEncoderPublic
  cases age : older i with
  | false =>
    have no := ep.age.symm.trans age
    refine ⟨t,v,[],⟨x,fun _ => ⟨rfl,rfl⟩,?_,by decide,x.skip age⟩,
      ⟨y,fun _ => ⟨rfl,rfl⟩,?_,by decide,y.skip no⟩,?_⟩
    · simp [age]
    · simp [no]
    · simp [recordObservations,age,no]
  | true =>
    have yes := ep.age.symm.trans age
    have first : RecordStart P.copy l s i j.val pt keys sig t :=
      ⟨x,age,h.valid,left.ok age,left.clear age,left.entry age⟩
    have second : RecordStart P.copy l u k j.val qt keys' sig' v :=
      ⟨y,yes,g.valid,right.ok yes,right.clear yes,right.entry yes⟩
    obtain ⟨A,B,tr,one,two,lstart,rstart,limit,events⟩ :=
      first.pair second pc sp pub.toSearchPublic (ep.length age)
    refine ⟨A,B,tr,⟨x,?_,fun _ => ⟨first,one⟩,limit,lstart⟩,
      ⟨y,?_,fun _ => ⟨second,two⟩,limit,rstart⟩,?_⟩
    · simp [age]
    · simp [yes]
    · simpa only [recordObservations,age,yes,if_true] using events

end Discv5.OnWhoareyou.X86_64
