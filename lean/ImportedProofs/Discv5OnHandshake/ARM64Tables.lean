import ImportedProofs.Discv5OnHandshake.ARM64Ledger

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

theorem probe_segment {s t ys q}
      (call : AtChild initial.pc l q .probe s)
      (work : q.work = l.scratch.base)
      (data : ChallengeView l i s.mem)
      (entry : ChallengeFind.ARM64.Entry s)
      (path : ChallengeFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 15519)
      (safe : ∀ e ∈ ys, ChallengeFind.ARM64.Granted s e) :
    Segment c i [.child .probe] s t := by
  refine Block.single (.probe path) (.probe call work data entry path limit safe) ?_
  intro e v other
  cases other with
  | probe alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.1 alt.2.1 path.2.1
    exact ⟨rfl,rfl⟩

theorem node_segment {s t ys q}
      (call : AtChild initial.pc l q .node s)
      (work : q.work = l.scratch.base)
      (data : Searchable l i s.mem)
      (entry : NodeFind.ARM64.Entry s)
      (path : NodeFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 105658)
      (safe : ∀ e ∈ ys, NodeFind.ARM64.Granted s e) :
    Segment c i [.child .node] s t := by
  refine Block.single (.node path) (.node call work data entry path limit safe) ?_
  intro e v other
  cases other with
  | node alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.1 alt.2.1 path.2.1
    exact ⟨rfl,rfl⟩

theorem put_segment {s t ys q}
      (call : AtChild initial.pc l q .put s)
      (work : q.work = l.scratch.base)
      (data : Cache l i s.mem)
      (entry : SessionPut.ExpectedARM64.EntryPolicy (childPC initial.pc (targetChild .put)) (sitePC initial.pc (resumeSite .put)) s)
      (path : SessionPut.ExpectedARM64.Completed (childPC initial.pc (targetChild .put)) (sitePC initial.pc (resumeSite .put)) s t ys)
      (limit : ys.length ≤ 123269) :
    Segment c i [.child .put] s t := by
  refine Block.single (.put path) (.put call work data entry path limit) ?_
  intro e v other
  cases other with
  | put alt =>
    obtain ⟨rfl,rfl⟩ := SessionPut.ARM64.replay_completed_unique alt.1 alt.2 path.1 path.2
    exact ⟨rfl,rfl⟩

theorem sender_segment {s t ys q}
      (call : AtChild initial.pc l q .sender s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.pc l q .initiator s t ys) :
    Segment c i [.child .sender] s t := by
  refine Block.single (.sender path.run) (.sender call work state path) ?_
  intro e v other
  cases other with
  | sender alt =>
    obtain ⟨_,_,_,_,_,_,unique,_⟩ := _root_.ARM64.discv5_copy.equal.termination _ path.entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path.run
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem recipient_segment {s t ys q}
      (call : AtChild initial.pc l q .recipient s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.pc l q .recipient s t ys) :
    Segment c i [.child .recipient] s t := by
  refine Block.single (.recipient path.run) (.recipient call work state path) ?_
  intro e v other
  cases other with
  | recipient alt =>
    obtain ⟨_,_,_,_,_,_,unique,_⟩ := _root_.ARM64.discv5_copy.equal.termination _ path.entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path.run
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem equal_segment {s t ys q}
      (call : AtChild initial.pc l q .equal s)
      (work : q.work = l.scratch.base)
      (entry : Requirements.ByteEqual.ARM64.Entry s)
      (path : Requirements.ByteEqual.ARM64.Completed s t ys)
      (limit : ys.length = 229) :
    Segment c i [.child .equal] s t := by
  refine Block.single (.equal path) (.equal call work entry path limit) ?_
  intro e v other
  cases other with
  | equal alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.completed_unique entry.returnOutside alt.2 path.1 path.2
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.ARM64
