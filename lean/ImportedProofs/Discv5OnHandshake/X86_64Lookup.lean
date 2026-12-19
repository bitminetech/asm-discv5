import ImportedProofs.Discv5OnHandshake.X86_64CheckSig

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


variable {q : Pointers} {j : Nat}

def peerStep (r : Plan Access) (i : Input) (j : Nat) : Option Nat → List (Part Access)
  | none => r.exit
  | some k => .native r.cached :: r.verify i j (.cached k)

theorem table_plan (r : Plan Access) (i : Input) (j : Nat) :
    r.table i j = r.invoke .node ++ (.native r.lookup :: peerStep r i j (lookup i)) := by
  unfold Plan.table
  cases lookup i <;> rfl

theorem complete_peer {result : Option Nat}
    (env : Boundary c i) (choice : lookup i = result)
    (x : Progress c i (.native (plan l initial).lookup :: peerStep (plan l initial) i j result) s)
    (pos : Positioned initial l q (resumeSite .node) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (matched : Matched l d i j c.offset (byteView s.mem))
    (empty : i.record.size = 0) (actual : s.regs.rax = located l i) :
    Done c i (.native (plan l initial).lookup :: peerStep (plan l initial) i j result) s (Result c i) := by
  obtain ⟨path,pc,memory⟩ := pos.noPeer
    env.host.platform.entry actual (env.host.platform.valid _)
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  refine Block.prepend (more := peerStep (plan l initial) i j result) (native_segment path) ?_
  have target := cached_branch (i := i) env.valid
  rw [choice] at target
  rw [target] at pc
  cases result with
  | none =>
    have bad := matched.no_peer env.valid empty ((located_zero env.valid).mpr choice)
    refine reject env after pc (same.symm ▸ prior) ?_
    intro j src k clear
    rw [bad]
    exact nofun
  | some k =>
    have selected : Selected l d i j c.offset (.cached k) (byteView s.mem) :=
      ⟨matched.found,matched.data,⟨empty,choice⟩,matched.peers,matched.ready⟩
    have member : located l i = member l k := by simp [located,choice]
    have arg : (noPeerState initial.rip (located l i) s).regs.rax = located l i := by
      exact actual
    obtain ⟨prep,site,mem⟩ := pc.fromCache
      env.host.platform.entry arg
    have looked : Progress c i (.native (plan l initial).cached :: (plan l initial).verify i j (.cached k)) _ := after
    obtain ⟨entered,eq⟩ := looked.localStep prep mem rfl
    have next := eq.trans same
    rw [← next] at prior selected
    have done := complete_verify (j := j) (src := .cached k) env entered site
      work state slot (congrArg (· + 32) member) flag prior selected
    have full := Block.prepend (native_segment (c := c) (i := i) prep) done
    exact full

theorem complete_table (env : Boundary c i)
    (x : Progress c i ((plan l initial).table i j) s)
    (pos : Positioned initial l q (entrySite .node) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (matched : Matched l d i j c.offset (byteView s.mem))
    (search : Searchable l i (byteView s.mem)) (empty : i.record.size = 0) :
    Done c i ((plan l initial).table i j) s (Result c i) := by
  rw [table_plan] at x ⊢
  let rest := .native (plan l initial).lookup :: peerStep (plan l initial) i j (lookup i)
  have head : Awaiting c i (.child .node :: rest) q .node s :=
    ⟨x,pos.cursor,pos.sp,pos.ctx⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have data := search.after_probe env.valid stable.scan
  obtain ⟨_,_,host,text⟩ := env.host.node _ _ entered.visit call
  obtain ⟨entry,t,events,path,limit,back,fixed,actual,grants,keep,saved⟩ :=
    node_run env.valid env.arch call work data host text
      (env.host.platform.valid _)
  have seg := node_segment (c := c) call work data entry path limit grants
  have y := Progress.advance (more := rest) entered seg saved fixed
  have pc := back.position (env.host.platform.image _ y.visit)
  have frame := intact_before env.valid (stable.trans keep)
  have done := complete_peer env rfl y pc work state slot flag
    (prior.advance env.valid frame.toUnchanged)
    (matched.advance env.valid (Classical.choice env.decoded) env.reply frame) empty actual
  exact Block.prepend (Block.append launch seg) done

end Discv5.OnHandshake.X86_64
