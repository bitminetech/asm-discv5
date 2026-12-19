import ImportedProofs.Discv5OnHandshake.X86_64Route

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



variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

theorem complete_consume (env : Boundary c i)
    (x : Progress c i (.native ((plan l initial).consume j) :: .native (plan l initial).route :: (plan l initial).deliver src) t)
    (pos : Positioned initial l q (resumeSite .put) t)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (before : Pending l i (byteView initial.mem) (byteView s.mem))
    (write : Installed l i k (byteView s.mem) (byteView t.mem))
    (accepted : Committed l d i j src k (byteView t.mem)) :
    Done c i (.native ((plan l initial).consume j) :: .native (plan l initial).route :: (plan l initial).deliver src) t (Result c i) := by
  have dec := Classical.choice env.decoded
  have bound := (matching ((accepted_iff dec).mp accepted.decision).challenge).1
  obtain ⟨path,pc,cleared⟩ := pos.consume env.valid bound slot
    env.host.platform.entry (env.host.markerSep j bound)
  have seg := native_segment (c := c) (i := i) path
  have y := Progress.advance (more := .native (plan l initial).route :: (plan l initial).deliver src)
    x seg (cleared.saved env.valid bound) rfl
  have after := accepted.consume env.valid dec env.reply (cleared.frame bound)
  exact Block.prepend seg (complete_route env y pc work flag after
    (Updated.prepare ⟨_,_,before,write,cleared⟩))

theorem complete_put (env : Boundary c i)
    (x : Progress c i (.child .put :: (.native ((plan l initial).consume j) :: .native (plan l initial).route :: (plan l initial).deliver src)) s)
    (call : AtChild initial.rip l q .put s)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (before : Pending l i (byteView initial.mem) (byteView s.mem))
    (authz : Authorized l d i j src k (byteView s.mem)) :
    Done c i (.child .put :: (.native ((plan l initial).consume j) :: .native (plan l initial).route :: (plan l initial).deliver src)) s (Result c i) := by
  obtain ⟨_,_,host,valid⟩ := env.host.put s q x.visit call
  obtain ⟨entry,t,events,path,limit,back,fixed,_,write⟩ :=
    install env.valid env.arch call work authz.cache authz.key host valid
  have seg := put_segment (c := c) call work authz.cache entry path limit
  have y := Progress.advance (more := (.native ((plan l initial).consume j) :: .native (plan l initial).route :: (plan l initial).deliver src)) x seg write.frame fixed
  have pc := back.position (env.host.platform.image t y.visit)
  have accepted := authz.commit env.valid (Classical.choice env.decoded) env.reply write
  exact Block.prepend seg (complete_consume (s := s) env y pc work slot flag before write accepted)

end Discv5.OnHandshake.X86_64
