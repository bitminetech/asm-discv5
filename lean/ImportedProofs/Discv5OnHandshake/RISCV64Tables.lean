import ImportedProofs.Discv5OnHandshake.RISCV64Ledger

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

theorem probe_segment {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .probe s)
      (work : q.work = l.scratch.base)
      (data : ChallengeView l i (ramView p s))
      (entry : ChallengeFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)))
      (path : ChallengeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)) s t ys)
      (limit : ys.length ≤ 20000)
      (safe : ∀ e ∈ ys, ChallengeFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)) e) :
    Segment c i [.child .probe] s t := by
  refine Block.single (.probe path) (.probe call work data entry path limit safe) ?_
  intro e v other
  cases other with
  | probe alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      RISCV64.discv5_challenge_find.equal.termination _ _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem node_segment {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .node s)
      (work : q.work = l.scratch.base)
      (data : Searchable l i (ramView p s))
      (entry : NodeFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)))
      (path : NodeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)) s t ys)
      (limit : ys.length ≤ 133521)
      (safe : ∀ e ∈ ys, NodeFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)) e) :
    Segment c i [.child .node] s t := by
  refine Block.single (.node path) (.node call work data entry path limit safe) ?_
  intro e v other
  cases other with
  | node alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      RISCV64.discv5_node_find.equal.termination _ _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem put_segment {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .put s)
      (work : q.work = l.scratch.base)
      (data : Cache l i (ramView p s))
      (entry : SessionPut.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .put)))
      (path : SessionPut.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .put)) s t ys)
      (limit : ys.length ≤ 155945) :
    Segment c i [.child .put] s t := by
  refine Block.single (.put path) (.put call work data entry path limit) ?_
  intro e v other
  cases other with
  | put alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.1 alt.2 path.2
    exact ⟨rfl,rfl⟩

theorem sender_segment {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .sender s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied (MessageDecrypt.RISCV64.handshakeAddress linked) l q .initiator p s t ys) :
    Segment c i [.child .sender] s t := by
  refine Block.single (.sender path.run) (.sender call work state path) ?_
  intro e v other
  cases other with
  | sender alt =>
    obtain ⟨rfl,rfl⟩ := Discv5.Copy.RISCV64.retires_first_unique alt.retires path.run.retires
      alt.returns path.run.returns alt.first path.run.first
    exact ⟨rfl,rfl⟩

theorem recipient_segment {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .recipient s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied (MessageDecrypt.RISCV64.handshakeAddress linked) l q .recipient p s t ys) :
    Segment c i [.child .recipient] s t := by
  refine Block.single (.recipient path.run) (.recipient call work state path) ?_
  intro e v other
  cases other with
  | recipient alt =>
    obtain ⟨rfl,rfl⟩ := Discv5.Copy.RISCV64.retires_first_unique alt.retires path.run.retires
      alt.returns path.run.returns alt.first path.run.first
    exact ⟨rfl,rfl⟩

open Discv5.Requirements.ByteEqual.RISCV64 Discv5.Model.ByteEqual.RISCV64 in
private theorem canonical_replay {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    ∃ final, FramedReplay (pc s) s (Model.ByteEqual.RISCV64.callTrace (pc s) (left s) (right s) (count s)) final ∧
      Preserves s final ∧ final.regs.get? .PC = some (Model.ByteEqual.RISCV64.link s) ∧
      final.regs.get? .x10 = some (referenceResult mapping s) := by
  have readable : readableTail (left s) (right s) (count s) (leftExtent s) (rightExtent s) := by
    intro i inside
    exact ⟨.inl (region_contains_offset (leftExtent s) entry.leftValid i inside),
      .inr (region_contains_offset (rightExtent s) entry.rightValid i inside)⟩
  exact replay_call entry.environment entry.atPC (left s) (right s) (remaining s) (Model.ByteEqual.RISCV64.link s)
    entry.leftRegister entry.rightRegister entry.countRegister entry.returnRegister entry.returnAligned readable

theorem equal_segment {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .equal s)
      (work : q.work = l.scratch.base)
      (entry : Requirements.ByteEqual.RISCV64.Entry (view p s) s)
      (path : Requirements.ByteEqual.RISCV64.Completed s t ys)
      (limit : ys.length = 292) :
    Segment c i [.child .equal] s t := by
  refine Block.single (.equal path) (.equal call work entry path limit) ?_
  intro e v other
  cases other with
  | equal alt =>
    obtain ⟨_,expected,_,returned,_⟩ := canonical_replay entry
    obtain ⟨rfl,rfl⟩ := (expected.match_prefix entry.returnOutside returned path.1).2.2 path.2
    obtain ⟨rfl,rfl⟩ := (expected.match_prefix entry.returnOutside returned alt.1).2.2 alt.2
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.RISCV64
