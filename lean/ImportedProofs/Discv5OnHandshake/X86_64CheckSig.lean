import ImportedProofs.Discv5OnHandshake.X86_64Status

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


variable {q : Pointers} {j : Nat} {src : Source}

theorem complete_verify (env : Boundary c i)
    (x : Progress c i ((plan l initial).verify i j src) s)
    (pos : Positioned initial l q (entrySite .verify) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (selected : Selected l d i j c.offset src (byteView s.mem)) :
    Done c i ((plan l initial).verify i j src) s (Result c i) := by
  rw [signature_plan] at x ⊢
  let rest := .native (plan l initial).invalid ::
    signatureStep (plan l initial) i j src (IDVerify.reference (identity i j src))
  have head : Awaiting c i (.child .verify :: rest) q .verify s :=
    ⟨x,pos.cursor,pos.sp,pos.ctx⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have keep := ResolvedFrame.intact env.valid stable
  have prepared := selected.advance env.valid dec env.reply keep
  have pending := prior.advance env.valid keep.toBeforeOpen.toUnchanged
  have reached : Reached i j src := ⟨prepared.found,prepared.origin.resolve_peer dec⟩
  obtain ⟨bound,source,data⟩ := prepared.credentials dec
  obtain ⟨host⟩ := env.host.signature m q entered.visit call
  obtain ⟨u,t,events,start,input,path,_,limit,_,back,fixed,answer⟩ :=
    IDVerify.X86_64.verify_run env.valid env.arch bound source call work state slot peer host data
  have args : IDVerify.X86_64.SignatureArgs l j src u.cpu := by
    rw [start]
    exact IDVerify.X86_64.signature_args call work state slot peer
  have seg := verify_segment (c := c) u call work state slot peer reached args input start
    path limit path.1.access
  have next := Progress.advance (more := rest) entered seg (answer.saved env.valid) fixed
  have pc := back.position (env.host.platform.image _ next.visit)
  have done := complete_status (s := m) env rfl next pc work state slot flag pending prepared rfl answer
  have full := Block.prepend launch (Block.prepend seg done)
  exact full

end Discv5.OnHandshake.X86_64
