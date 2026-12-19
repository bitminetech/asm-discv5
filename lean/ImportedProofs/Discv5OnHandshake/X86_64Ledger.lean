import ImportedProofs.Discv5OnHandshake.X86_64Stream
import ImportedProofs.Discv5OnHandshake.Block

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

inductive Audit (c : Driver auth l code d b initial) (i : Input) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {s t ops}
      (path : Replay initial.rip (continuation initial) s ops t) :
      Audit c i (.native ops) s (.native ops) t
  | probe {s t ys q}
      (call : AtChild initial.rip l q .probe s)
      (work : q.work = l.scratch.base)
      (data : ChallengeView l i (byteView s.mem))
      (entry : ChallengeFind.X86_64.Entry c.scanAuthority s)
      (path : ChallengeFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 19998)
      (safe : ∀ e ∈ ys, ChallengeFind.X86_64.Granted c.scanAuthority s e) :
      Audit c i (.child .probe) s (.probe ys) t
  | decode {s t q ys} (x : ENRDecode.X86_64.Invocation (deployment l initial.rip c.record))
      (call : AtChild initial.rip l q .decode s)
      (work : q.work = l.scratch.base)
      (off : x.off = 24) (wire : x.wire = i.record)
      (entryState : x.cpu = s)
      (path : x.Completed ys t)
      (safe : ENRDecode.X86_64.SerialResult (deployment l initial.rip c.record).scope s t i.record ys) :
      Audit c i (.child .decode) s (.decode ys) t
  | equal {s t ys q g}
      (call : AtChild initial.rip l q .equal s)
      (work : q.work = l.scratch.base)
      (entry : Requirements.ByteEqual.X86_64.Entry g s)
      (path : Requirements.ByteEqual.X86_64.Completed s t ys)
      (limit : ys.length = 295) :
      Audit c i (.child .equal) s (.equal ys) t
  | node {s t ys q g}
      (call : AtChild initial.rip l q .node s)
      (work : q.work = l.scratch.base)
      (data : Searchable l i (byteView s.mem))
      (entry : NodeFind.X86_64.Entry g s)
      (path : NodeFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 135273)
      (safe : ∀ e ∈ ys, NodeFind.X86_64.Granted g s e) :
      Audit c i (.child .node) s (.node ys) t
  | verify {s t q j src ys addr} (x : IDVerify.X86_64.Invocation c.signature addr)
      (call : AtChild initial.rip l q .verify s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
      (reached : Reached i j src)
      (args : IDVerify.X86_64.SignatureArgs l j src x.cpu)
      (input : IDVerify.X86_64.inputs x.cpu = identity i j src)
      (entryState : x.cpu = s)
      (path : x.Scheduled (MessageDecrypt.X86_64.noPeer x.outer) 0 ys t)
      (limit : ys.length ≤ IDVerify.X86_64.instructionBudget)
      (safe : ∀ e ∈ ys, CallAccess x.outer (IDVerify.X86_64.InstructionObservation.access e)) :
      Audit c i (.child .verify) s (.verify ys) t
  | sender {s t ys q g}
      (call : AtChild initial.rip l q .sender s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.rip l q .initiator g s t ys) :
      Audit c i (.child .sender) s (.copy ys) t
  | recipient {s t ys q g}
      (call : AtChild initial.rip l q .recipient s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.rip l q .recipient g s t ys) :
      Audit c i (.child .recipient) s (.copy ys) t
  | derive {s t ys q j src}
      (call : AtChild initial.rip l q .derive s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base)
      (signed : Authenticator i j src)
      (path : DeriveKeys.X86_64.Derived c.derive initial.rip l q i j s t ys) :
      Audit c i (.child .derive) s (.derive ys) t
  | decrypt {s t ys k q}
      (call : AtChild initial.rip l q .openMessage s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i k)
      (entry : MessageDecrypt.X86_64.Entry (childPC initial.rip (targetChild .openMessage)) c.decryptCopy c.gcm c.copyWord c.gcmWord c.openAuthority s
        (packetList i c.offset) i.header (readKey k) 1304)
      (path : Crypto.X86_64.Linked.LinkedReplay
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .openMessage))
          c.decryptCopy c.gcm c.copyWord c.gcmWord) c.openAuthority s ys t)
      (ret : t.rip = sitePC initial.rip (resumeSite .openMessage))
      (limit : ys.length ≤ MessageDecrypt.X86_64.openBudget i.packet i.header)
      (safe : ∀ e ∈ ys, CallAccess
        (MessageDecrypt.X86_64.parentScope (childPC initial.rip (targetChild .openMessage)) c.decryptCopy c.gcm s (packetList i c.offset) 1304)
        (ReportedAccess e.1 e.2.1 e.2.2)) :
      Audit c i (.child .openMessage) s (.decrypt ys) t
  | put {s t ys q g}
      (call : AtChild initial.rip l q .put s)
      (work : q.work = l.scratch.base)
      (data : Cache l i (byteView s.mem))
      (entry : SessionPut.ExpectedX86_64.EntryPolicy g (putGrants g) (putGrants g) (sitePC initial.rip (resumeSite .put)) s)
      (path : SessionPut.ExpectedX86_64.Completed (sitePC initial.rip (resumeSite .put)) s t ys)
      (limit : ys.length ≤ 157585) :
      Audit c i (.child .put) s (.put ys) t
  | add {s t ys q g} {r : ENRDecode.CheckedRecord}
      (call : AtChild initial.rip l q .add s)
      (work : q.work = l.scratch.base)
      (good : ENRDecode.reference 10240 i.record = .checked r)
      (entry : NodeAdd.X86_64.Entry g s r.record)
      (path : NodeAdd.X86_64.Completed s t ys)
      (limit : ys.length ≤ OnAddNode.Target.x86_64.nodeSteps) :
      Audit c i (.child .add) s (.add ys) t
  | dispatch {s t ys j q}
      (call : AtChild initial.rip l q .dispatch s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i j) (valid : authenticated i j)
      (entry : HandleMessage.X86_64.Boundary (c.handler i j s) (plaintext i j) 24)
      (path : HandleMessage.X86_64.Execution (c.handler i j s) (plaintext i j) 24 ys t)
      (limit : HandleMessage.X86_64.Budget (c.handler i j s) (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList))
        (ys.map HandleMessage.X86_64.Event.steps).sum)
      (safe : HandleMessage.X86_64.Protected (c.handler i j s) (plaintext i j) 24 ys t)
      (settled : HandleMessage.X86_64.Settlement (c.handler i j s) (plaintext i j) 24 ys t) :
      Audit c i (.child .dispatch) s (.dispatch ys) t

abbrev Segment (c : Driver auth l code d b initial) (i : Input) := Block (Step c i) (Audit c i)
abbrev Done (c : Driver auth l code d b initial) (i : Input) := Complete (Step c i) (Audit c i)

theorem native_segment {ops} (path : Replay initial.rip (continuation initial) s ops t) :
    Segment c i [.native ops] s t := by
  refine Block.single (.native path rfl) (.native path) ?_
  intro e v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.X86_64
