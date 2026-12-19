import ImportedProofs.Discv5OnHandshake.ARM64Stream
import ImportedProofs.Discv5OnHandshake.Block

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

inductive Audit (c : Driver l code d b initial) (i : Input) :
    Part Access → State → Event → State → Prop where
  | native {s t ops}
      (path : Replay initial.pc (continuation initial) s ops t) :
      Audit c i (.native ops) s (.native ops) t
  | probe {s t ys q}
      (call : AtChild initial.pc l q .probe s)
      (work : q.work = l.scratch.base)
      (data : ChallengeView l i s.mem)
      (entry : ChallengeFind.ARM64.Entry s)
      (path : ChallengeFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 15519)
      (safe : ∀ e ∈ ys, ChallengeFind.ARM64.Granted s e) :
      Audit c i (.child .probe) s (.probe ys) t
  | decode {s t q ys} (x : ENRDecode.ARM64.Invocation (deployment l initial.pc c.record))
      (call : AtChild initial.pc l q .decode s)
      (work : q.work = l.scratch.base)
      (off : x.off = 24) (wire : x.wire = i.record)
      (entryState : x.cpu = s)
      (path : x.Scheduled (Discv5.Hash.ARM64.stationary (deployment l initial.pc c.record).scope) 0 ys t)
      (safe : let z := deployment l initial.pc c.record
        ENRDecode.ARM64.ScheduledResult z.base z.target z.scratch z.out i.record
          (Discv5.Hash.ARM64.stationary z.scope) 0 s ys t) :
      Audit c i (.child .decode) s (.decode ys) t
  | equal {s t ys q}
      (call : AtChild initial.pc l q .equal s)
      (work : q.work = l.scratch.base)
      (entry : Requirements.ByteEqual.ARM64.Entry s)
      (path : Requirements.ByteEqual.ARM64.Completed s t ys)
      (limit : ys.length = 229) :
      Audit c i (.child .equal) s (.equal ys) t
  | node {s t ys q}
      (call : AtChild initial.pc l q .node s)
      (work : q.work = l.scratch.base)
      (data : Searchable l i s.mem)
      (entry : NodeFind.ARM64.Entry s)
      (path : NodeFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 105658)
      (safe : ∀ e ∈ ys, NodeFind.ARM64.Granted s e) :
      Audit c i (.child .node) s (.node ys) t
  | verify {s t q j src ys} (x : IDVerify.ARM64.Invocation c.signature)
      (call : AtChild initial.pc l q .verify s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
      (reached : Reached i j src)
      (args : IDVerify.ARM64.SignatureArgs l j src x.cpu)
      (input : IDVerify.ARM64.inputs x.cpu = identity i j src)
      (entryState : x.cpu = s)
      (path : x.Scheduled (Discv5.Hash.ARM64.stationary (IDVerify.ARM64.callScope c.signature x.cpu)) 0 ys t)
      (limit : ys.length ≤ IDVerify.ARM64.instructionBudget)
      (safe : ∀ e ∈ ys, CallAccess (IDVerify.ARM64.callScope c.signature s) (observedAccessEvent e)) :
      Audit c i (.child .verify) s (.verify ys) t
  | sender {s t ys q}
      (call : AtChild initial.pc l q .sender s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.pc l q .initiator s t ys) :
      Audit c i (.child .sender) s (.copy ys) t
  | recipient {s t ys q}
      (call : AtChild initial.pc l q .recipient s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied initial.pc l q .recipient s t ys) :
      Audit c i (.child .recipient) s (.copy ys) t
  | derive {s t ys q j src}
      (call : AtChild initial.pc l q .derive s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base)
      (signed : Authenticator i j src)
      (path : DeriveKeys.ARM64.Derived c.derive initial.pc l q i j s t ys) :
      Audit c i (.child .derive) s (.derive ys) t
  | decrypt {s t ys k q}
      (call : AtChild initial.pc l q .openMessage s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i k)
      (entry : MessageDecrypt.ARM64.Entry (childPC initial.pc (targetChild .openMessage)) c.decryptCopy c.gcm c.decryptCalls s
        (packetList i c.offset) i.header (readKey k) 1304)
      (path : Crypto.ARM64.Linked.LinkedExecution
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .openMessage))
          c.decryptCopy c.gcm c.decryptCalls) s ys t)
      (ret : t.pc = sitePC initial.pc (resumeSite .openMessage))
      (limit : ys.length ≤ MessageDecrypt.ARM64.openBudget i.packet i.header)
      (safe : ∀ e ∈ ys, CallAccess
        (MessageDecrypt.ARM64.parentScope (childPC initial.pc (targetChild .openMessage)) c.decryptCopy c.gcm s 1304 1304)
        (observedAccessEvent e)) :
      Audit c i (.child .openMessage) s (.decrypt ys) t
  | put {s t ys q}
      (call : AtChild initial.pc l q .put s)
      (work : q.work = l.scratch.base)
      (data : Cache l i s.mem)
      (entry : SessionPut.ExpectedARM64.EntryPolicy (childPC initial.pc (targetChild .put)) (sitePC initial.pc (resumeSite .put)) s)
      (path : SessionPut.ExpectedARM64.Completed (childPC initial.pc (targetChild .put)) (sitePC initial.pc (resumeSite .put)) s t ys)
      (limit : ys.length ≤ 123269) :
      Audit c i (.child .put) s (.put ys) t
  | add {s t ys q} {r : ENRDecode.CheckedRecord}
      (call : AtChild initial.pc l q .add s)
      (work : q.work = l.scratch.base)
      (good : ENRDecode.reference 10240 i.record = .checked r)
      (entry : NodeAdd.ARM64.Entry s r.record)
      (path : NodeAdd.ARM64.Completed s t ys)
      (limit : ys.length ≤ OnAddNode.Target.arm64.nodeSteps) :
      Audit c i (.child .add) s (.add ys) t
  | dispatch {s t ys j q}
      (call : AtChild initial.pc l q .dispatch s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i j) (valid : authenticated i j)
      (entry : HandleMessage.ARM64.Boundary (c.handler i j s) (plaintext i j) 24)
      (path : HandleMessage.ARM64.Execution (c.handler i j s) (plaintext i j) 24 ys t)
      (limit : HandleMessage.ARM64.Budget (c.handler i j s) (HandleMessage.ARM64.parts s l 24
        (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList))
        (ys.map HandleMessage.ARM64.Event.steps).sum)
      (safe : HandleMessage.ARM64.Protected (c.handler i j s) (plaintext i j) 24 ys t)
      (settled : HandleMessage.ARM64.Settlement (c.handler i j s) (plaintext i j) 24 ys t) :
      Audit c i (.child .dispatch) s (.dispatch ys) t

abbrev Segment (c : Driver l code d b initial) (i : Input) := Block (Step c i) (Audit c i)
abbrev Done (c : Driver l code d b initial) (i : Input) := Complete (Step c i) (Audit c i)

theorem native_segment {ops} (path : Replay initial.pc (continuation initial) s ops t) :
    Segment c i [.native ops] s t := by
  refine Block.single (.native path rfl) (.native path) ?_
  intro e v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.ARM64
