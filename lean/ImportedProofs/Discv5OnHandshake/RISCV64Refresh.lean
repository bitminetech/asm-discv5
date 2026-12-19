import ImportedProofs.Discv5OnHandshake.RISCV64Finish

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


variable {q : Pointers} {j : Nat} {row : NodeAdd.CheckedRecord} {k : SessionKeys}

theorem complete_add (env : Boundary c i)
    (head : Awaiting c i (.child .add :: ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invoke .dispatch ++ (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) q .add s)
    (work : q.work = l.scratch.base)
    (accepted : Committed l d i j (.supplied row) k (ramView p s))
    (effect : Prepared l i j k (ramView p initial) (ramView p s)) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver (.supplied row)) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have ok := (accepted_iff dec).mp accepted.decision
  have bound := (matching ok.challenge).1
  have prepared := effect.advance stable
  have before := accepted.consume env.valid dec env.reply stable.scan
  obtain ⟨r,size,eq,good,_,published⟩ := before.origin
  subst row
  obtain ⟨routing,packet⟩ := prepared.routing env.valid bound
  have table := env.table m q call work routing packet
  have host := env.host.add m q entered.visit call
  obtain ⟨entry,t,events,path,limit,back,fixed,result,frame⟩ :=
    OnAddNode.Handshake.RISCV64.add_run env.valid env.arch call work before.ptr host table
      env.ipv4 env.ipv6 dec good size before.record published
      (fun a b ha => env.host.platform.unique a ha b)
  have block := add_segment (c := c) call work good entry path limit
  have next := Progress.advance (more := (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invoke .dispatch ++ (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)
    entered block (frame.saved env.valid) fixed
  have pos := back.position
  have routed : Routed p linked l i j (.supplied (OnAddNode.routed i.record r size)) k initial t :=
    ⟨m,t,q,r,size,rfl,good,call,work,table,before.record,published,prepared,result,frame,Intact.refl _ _⟩
  have delivery := before.delivery.add env.valid env.reply frame
  have args : Awaiting c i (.child .dispatch :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit) q .dispatch t :=
    ⟨next,pos.pc,pos.sp,pos.ctx⟩
  exact Block.prepend (Block.append launch block)
    (complete_dispatch env args work before.decision delivery routed)

end Discv5.OnHandshake.RISCV64
