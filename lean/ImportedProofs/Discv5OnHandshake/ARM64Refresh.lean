import ImportedProofs.Discv5OnHandshake.ARM64Finish

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


variable {q : Pointers} {j : Nat} {row : NodeAdd.CheckedRecord} {k : SessionKeys}

theorem complete_add (env : Boundary c i)
    (head : Awaiting c i (.child .add :: ((plan l initial).invoke .dispatch ++ (plan l initial).exit)) q .add s)
    (work : q.work = l.scratch.base)
    (accepted : Committed l d i j (.supplied row) k s.mem)
    (effect : Prepared l i j k initial.mem s.mem) :
    Done c i ((plan l initial).deliver (.supplied row)) s (Result c i) := by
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
    OnAddNode.Handshake.ARM64.add_run env.valid env.arch call work before.ptr host table
      env.ipv4 env.ipv6 dec good size before.record published
  have block := add_segment (c := c) call work good entry path limit
  have next := Progress.advance (more := (plan l initial).invoke .dispatch ++ (plan l initial).exit)
    entered block (frame.saved env.valid) fixed
  have pos := back.position (env.host.platform.image t next.visit)
  have routed : Routed l i j (.supplied (OnAddNode.routed i.record r size)) k initial t :=
    ⟨m,t,q,r,size,rfl,good,call,work,table,before.record,published,prepared,result,frame,Intact.refl _ _⟩
  have delivery := before.delivery.add env.valid env.reply frame
  have args : Awaiting c i (.child .dispatch :: (plan l initial).exit) q .dispatch t :=
    ⟨next,pos.cursor,pos.sp,pos.ctx⟩
  exact Block.prepend (Block.append launch block)
    (complete_dispatch env args work before.decision delivery routed)

end Discv5.OnHandshake.ARM64
