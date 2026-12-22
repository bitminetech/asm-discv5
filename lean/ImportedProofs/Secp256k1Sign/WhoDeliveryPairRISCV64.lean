import ImportedProofs.Secp256k1Sign.WhoDeliveryRunRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendPacket.RISCV64 (Transcript Completed)
open Discv5.RequestsResend.RISCV64 (Driver Boundary Execution Settlement Event)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}


theorem AtSend.deliver (x : AtSend r i j.val pt keys sig s m n)
    (y : AtSend d k j.val qt keys' sig' t m' n')
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : DeliveryAccess r p a b actual bind i j pt keys sig code s n)
    (right : DeliveryAccess d p c e actual bind k j qt keys' sig' code t n')
    (pub : Public i k) (common : Common r d) :
    ∃ out otherOut X Y tr,
      DeliveryRun r p a b actual bind i j pt keys sig out code s n X tr ∧
      DeliveryRun d p c e actual bind k j qt keys' sig' otherOut code t n' Y tr ∧
      X.observations r s = Y.observations d t ∧ tr.queue.length ≤ 18000 ∧
      tr.nonce.length = 86 ∧ tr.scan.length ≤ 354 ∧
      RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys out) (request i j.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' otherOut) (request k j.val))
        (ramView p X.resend) (ramView p Y.resend) (ramView p X.scanned) (ramView p Y.scanned) := by
  obtain ⟨z,out,issued,start⟩ := x.issue h.valid h.pending left.send
  obtain ⟨z',otherOut,issued',next⟩ := y.issue g.valid g.pending right.send
  obtain ⟨u,v,queue,sent,sent',afterSend,afterSend',limit⟩ := start.pair next common (h.send pub)
  obtain ⟨w,one⟩ := afterSend.nonce
  obtain ⟨w',two⟩ := afterSend'.nonce
  have lp : QueuePath r p a actual i j pt keys sig out s n z u w queue :=
    ⟨issued,start,sent,afterSend,one⟩
  have rp : QueuePath d p c actual k j qt keys' sig' otherOut t n' z' v w' queue :=
    ⟨issued',next,sent',afterSend',two⟩
  have rights := left.copy lp
  have rights' := right.copy rp
  obtain ⟨lcopy,rcopy,nonce,move,move',cost,nonceEvents⟩ :=
    one.pair two rights rights' common pub.toSearchPublic
  obtain ⟨lscan,first⟩ := one.advance h.space h.valid h.pending h.counts rights move (left.stamp lp move)
  obtain ⟨rscan,second⟩ := two.advance g.space g.valid g.pending g.counts rights' move' (right.stamp rp move')
  have lhost := left.scan lp move first
  have rhost := right.scan rp move' second
  have frame : (forResend i).layout = (forResend k).layout := by
    unfold forResend
    rw [pub.layout]
  rw [← frame,← pub.layout,← common.pc,← common.link] at rhost
  obtain ⟨C,lc,sites⟩ := lhost
  obtain ⟨D,rc,sites'⟩ := rhost
  have li := h.scan start.reference
  have ri := g.scan next.reference
  have same := pub.resend j h.pending _ _ _ _ li.packetProof ri.packetProof
  obtain ⟨es,final,final',run,run',bound,paid,paid',done,done',exit,release⟩ :=
    first.pair second C D lc rc li ri same common pub.layout
      (fun j => (sites j).trans (sites' j).symm) left.ret right.ret
  refine ⟨out,otherOut,⟨z,u,w,lcopy,lscan,final⟩,⟨z',v,w',rcopy,rscan,final'⟩,⟨queue,nonce,es⟩,
    ⟨lp,rights,move,first,⟨C,lc,sites,run,paid⟩,done⟩,
    ⟨rp,rights',move',second,?_,done'⟩,?_,limit,cost,bound,release⟩
  · rw [← frame,← pub.layout,← common.pc,← common.link]
    exact ⟨D,rc,sites',run',paid'⟩
  · exact Prod.ext (x.events y common) (Prod.ext nonceEvents
      (Prod.ext (first.events second common pub.toSearchPublic) exit))

end Discv5.OnWhoareyou.RISCV64
