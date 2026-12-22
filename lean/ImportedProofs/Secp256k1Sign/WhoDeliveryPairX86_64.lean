import ImportedProofs.Secp256k1Sign.WhoDeliveryRunX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.RequestsResend.X86_64 (Driver Boundary Execution Settlement Event)
open Discv5.SendPacket.X86_64 (Transcript)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

variable {permissions : SendPacket.X86_64.Grants} {cp cq : Copy.X86_64.Grants}
    {auth aux : MsgFinish.X86_64.Authority}

theorem AtSend.deliver (a : AtSend s i j.val pt keys sig u)
    (b : AtSend t k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : DeliveryAccess l actual permissions cp auth bind s i j pt keys sig code u)
    (right : DeliveryAccess l actual permissions cq aux bind t k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) :
    ∃ out other x y tr,
      DeliveryRun l actual permissions cp auth bind s i j pt keys sig out code u x tr ∧
      DeliveryRun l actual permissions cq aux bind t k j qt keys' sig' other code v y tr ∧
      x.observations l u = y.observations l v ∧
      tr.queue.length ≤ 2740 ∧ tr.nonce.length ≤ 16 ∧
      tr.scan.length ≤ 354 ∧
      RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys out) (request i j.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' other) (request k j.val))
        (byteView (invokeSite l .resend x.copied).mem) (byteView (invokeSite l .resend y.copied).mem)
        (byteView x.scanned.mem) (byteView y.scanned.mem) := by
  obtain ⟨out,start⟩ := a.issue h.valid h.pending left.sendPC left.clear
  obtain ⟨other,next⟩ := b.issue g.valid g.pending right.sendPC right.clear
  obtain ⟨x,y,queue,ax,by',bound⟩ := start.pair next left.send right.send pc sp (h.send pub)
  have one := ax.nonce h.space.valid left.noncePC left.safe
  have two := by'.nonce g.space.valid right.noncePC right.safe
  have e := left.copy start ax
  have f := right.copy next by'
  obtain ⟨p,q,nonce,moved,copied,limit⟩ := one.pair two e f pc sp pub.toSearchPublic
  have lscan := one.advance h.space left.ret.arch left.ret.top h.valid h.pending h.counts e moved left.scanPC left.safe
  have rscan := two.advance g.space right.ret.arch right.ret.top g.valid g.pending g.counts f copied right.scanPC right.safe
  have lhost := left.scan start ax moved lscan
  have rhost := right.scan next by' copied rscan
  have frame : (forResend i).layout = (forResend k).layout := by
    unfold forResend
    rw [pub.layout]
  rw [← frame,← pub.layout] at rhost
  obtain ⟨c,first,sites⟩ := lhost
  obtain ⟨d,second,sites'⟩ := rhost
  have li := h.scan start.reference
  have ri := g.scan next.reference
  have same := pub.resend j h.pending _ _ _ _ li.packetProof ri.packetProof
  obtain ⟨es,m,n,run,run',cost,paid,paid',sent,sent',exit,release⟩ :=
    lscan.pair rscan c d first second li ri same pc sp
      (fun j => (sites j).trans (sites' j).symm) pub.layout left.ret right.ret
  rw [pub.layout] at sent'
  refine ⟨out,other,⟨x,p,m⟩,⟨y,q,n⟩,⟨queue,nonce,es⟩,
    ⟨start,ax,left.send,one,e,moved,lscan,⟨c,first,sites,run,paid⟩,sent⟩,
    ⟨next,by',right.send,two,f,copied,rscan,?_,sent'⟩,?_,bound,limit,cost,release⟩
  · rw [← frame,← pub.layout]
    exact ⟨d,second,sites',run',paid'⟩
  · obtain ⟨ap,ip,_⟩ := one.call.leave e moved
    obtain ⟨bq,iq,_⟩ := two.call.leave f copied
    exact Prod.ext (a.events b pc sp l) (Prod.ext (ax.events by' pc sp l)
      (Prod.ext (ap.stamp_events bq pc sp pub.toSearchPublic ip iq l) exit))

end Discv5.OnWhoareyou.X86_64
