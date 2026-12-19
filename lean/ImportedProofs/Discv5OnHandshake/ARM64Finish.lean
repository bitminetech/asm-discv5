import ImportedProofs.Discv5OnHandshake.ARM64Outcome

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


variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

theorem complete_dispatch (env : Boundary c i)
    (head : Awaiting c i (.child .dispatch :: (plan l initial).exit) q .dispatch s)
    (work : q.work = l.scratch.base)
    (accepted : reference i = .accepted j src k (plaintext i k))
    (ready : Delivery l d i k s.mem)
    (effect : Routed l i j src k initial s) :
    Done c i ((plan l initial).invoke .dispatch ++ (plan l initial).exit) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have ok := (accepted_iff dec).mp accepted
  have key : UsesKey i k := ⟨_,ok.challenge,ok.key⟩
  have outcome := effect.advance stable
  have arrival := ready.scan env.valid env.reply stable.scan
  have dir := env.directory _ _ _ _ ok outcome
  obtain ⟨host,handler⟩ := env.host.dispatch m q k entered.visit key ok.tag call
  obtain ⟨entry,es,v,path,_⟩ := HandleMessage.ARM64.deliver (c := c.handler i k m)
    work env.valid env.arch arrival call env.host.held host env.reply dir handler
  refine Block.prepend (more := .child .dispatch :: (plan l initial).exit) launch ?_
  refine dispatch_cons env.valid env.arch env.host.held call work key ok.tag entry path ?_
  intro t events run result receipt resume saves fixed
  have step : Step c i (.child .dispatch) m (.dispatch events) t := .dispatch key run
  have next : Progress c i (plan l initial).exit t :=
    ⟨Prefix.next (ops := [.child .dispatch]) entered.reached (.single step),
      entered.saves.trans saves,fixed.trans entered.fixed⟩
  have atExit := resume.position (env.host.platform.image t next.visit)
  obtain ⟨u,leave,mem,abi⟩ := exit_segment env.valid env.arch env.host next atExit
  refine Block.complete leave ⟨abi,?_⟩
  rw [accepted]
  exact ⟨rfl,m,t,events,outcome,arrival,entry,run,result,receipt,mem⟩

end Discv5.OnHandshake.ARM64
