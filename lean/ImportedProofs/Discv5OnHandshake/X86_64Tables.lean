import ImportedProofs.Discv5OnHandshake.X86_64Ledger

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

theorem probe_segment {s t ys q}
      (call : AtChild initial.rip l q .probe s)
      (work : q.work = l.scratch.base)
      (data : ChallengeView l i (byteView s.mem))
      (entry : ChallengeFind.X86_64.Entry c.scanAuthority s)
      (path : ChallengeFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 19998)
      (safe : ∀ e ∈ ys, ChallengeFind.X86_64.Granted c.scanAuthority s e) :
    Segment c i [.child .probe] s t := by
  refine Block.single (.probe path) (.probe call work data entry path limit safe) ?_
  intro e v other
  cases other with
  | probe alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      X86_64.discv5_challenge_find.equal.termination _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem node_segment {s t ys q g}
      (call : AtChild initial.rip l q .node s)
      (work : q.work = l.scratch.base)
      (data : Searchable l i (byteView s.mem))
      (entry : NodeFind.X86_64.Entry g s)
      (path : NodeFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 135273)
      (safe : ∀ e ∈ ys, NodeFind.X86_64.Granted g s e) :
    Segment c i [.child .node] s t := by
  refine Block.single (.node path) (.node call work data entry path limit safe) ?_
  intro e v other
  cases other with
  | node alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      X86_64.discv5_node_find.equal.termination _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem put_segment {s t ys q g}
      (call : AtChild initial.rip l q .put s)
      (work : q.work = l.scratch.base)
      (data : Cache l i (byteView s.mem))
      (entry : SessionPut.ExpectedX86_64.EntryPolicy g (putGrants g) (putGrants g) (sitePC initial.rip (resumeSite .put)) s)
      (path : SessionPut.ExpectedX86_64.Completed (sitePC initial.rip (resumeSite .put)) s t ys)
      (limit : ys.length ≤ 157585) :
    Segment c i [.child .put] s t := by
  refine Block.single (.put path) (.put call work data entry path limit) ?_
  intro e v other
  cases other with
  | put alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.finished_unique path.1 alt.2 path.2
    exact ⟨rfl,rfl⟩

theorem sender_segment {s t ys q g}
      (call : AtChild initial.rip l q .sender s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.rip l q .initiator g s t ys) :
    Segment c i [.child .sender] s t := by
  refine Block.single (.sender path.run) (.sender call work state path) ?_
  intro e v other
  cases other with
  | sender alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.run.1 alt.2 path.run.2
    exact ⟨rfl,rfl⟩

theorem recipient_segment {s t ys q g}
      (call : AtChild initial.rip l q .recipient s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.rip l q .recipient g s t ys) :
    Segment c i [.child .recipient] s t := by
  refine Block.single (.recipient path.run) (.recipient call work state path) ?_
  intro e v other
  cases other with
  | recipient alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.run.1 alt.2 path.run.2
    exact ⟨rfl,rfl⟩

theorem equal_segment {s t ys q g}
      (call : AtChild initial.rip l q .equal s)
      (work : q.work = l.scratch.base)
      (entry : Requirements.ByteEqual.X86_64.Entry g s)
      (path : Requirements.ByteEqual.X86_64.Completed s t ys)
      (limit : ys.length = 295) :
    Segment c i [.child .equal] s t := by
  refine Block.single (.equal path) (.equal call work entry path limit) ?_
  intro e v other
  cases other with
  | equal alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.completed_unique entry.returnOutside alt.2 path.1 path.2
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.X86_64
