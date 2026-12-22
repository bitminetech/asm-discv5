import ImportedProofs.Discv5OnMessagePacket.RISCV64Footprint
import ImportedProofs.Discv5OnHandshake.RISCV64Stream
import ImportedProofs.Discv5OnHandshake.Block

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

inductive Audit (c : Driver p linked l code d b initial) (i : Input) :
    Part Access → Machine → Event → Machine → Prop where
  | native {s t ops}
      (path : BodyReplay (MessageDecrypt.RISCV64.handshakeAddress linked) (link initial) s ops t)
      (frame : OnMessagePacket.RISCV64.NativeFrame p initial s t ops) :
      Audit c i (.native ops) s (.native ops) t
  | probe {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .probe s)
      (work : q.work = l.scratch.base)
      (data : ChallengeView l i (ramView p s))
      (entry : ChallengeFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)))
      (path : ChallengeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)) s t ys)
      (limit : ys.length ≤ 20000)
      (safe : ∀ e ∈ ys, ChallengeFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)) e) :
      Audit c i (.child .probe) s (.probe ys) t
  | decode {s t q ys out} (x : ENRDecode.RISCV64.Lane c.record (recordList i) 10240)
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .decode s)
      (work : q.work = l.scratch.base)
      (entryState : x.start = s)
      (entry : Nonempty (ENRDecode.RISCV64.Entry x))
      (zero : x.s.regs[0] = 0#64) (ram : x.ram = decoderRAM l p)
      (idle : ∀ k, x.env k = none)
      (path : x.Scheduled 0 ys t out)
      (done : ENRDecode.RISCV64.Finished x t out)
      (retired : ENRDecode.RISCV64.Retired (x.s.reg 1) x.start ys.steps t)
      (limit : ys.steps ≤ ENRDecode.RISCV64.decoderBound c.record) :
      Audit c i (.child .decode) s (.decode ys.steps) t
  | equal {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .equal s)
      (work : q.work = l.scratch.base)
      (entry : Requirements.ByteEqual.RISCV64.Entry (view p s) s)
      (path : Requirements.ByteEqual.RISCV64.Completed s t ys)
      (limit : ys.length = 292) :
      Audit c i (.child .equal) s (.equal ys) t
  | node {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .node s)
      (work : q.work = l.scratch.base)
      (data : Searchable l i (ramView p s))
      (entry : NodeFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)))
      (path : NodeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)) s t ys)
      (limit : ys.length ≤ 133521)
      (safe : ∀ e ∈ ys, NodeFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)) e) :
      Audit c i (.child .node) s (.node ys) t
  | verify {s t q j src ys count out} (x : IDVerify.RISCV64.Invocation c.signature)
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .verify s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
      (reached : Reached i j src)
      (args : IDVerify.RISCV64.SignatureArgs l j src x.cpu)
      (input : IDVerify.RISCV64.inputs x.cpu = identity i j src)
      (entryState : x.entered = s)
      (mapping : ∃ h : IDVerify.RISCV64.SignatureHost l p c.signature s x.cpu, x.layout = h.memory ∧ x.ordinary = c.signatureRAM s)
      (path : x.Scheduled (fun _ => none) 0 ys count t out)
      (limit : count ≤ IDVerify.RISCV64.invocationBound)
      (safe : ∀ e ∈ ys, e.Within x.layout.observed) :
      Audit c i (.child .verify) s (.verify ys count) t
  | sender {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .sender s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied (MessageDecrypt.RISCV64.handshakeAddress linked) l q .initiator p s t ys) :
      Audit c i (.child .sender) s (.copy ys) t
  | recipient {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .recipient s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (path : Copied (MessageDecrypt.RISCV64.handshakeAddress linked) l q .recipient p s t ys) :
      Audit c i (.child .recipient) s (.copy ys) t
  | derive {s t ys q j src}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .derive s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base)
      (signed : Authenticator i j src)
      (data : (keyBuffers l j).input (ramView p s) = derivation i j)
      (path : DeriveKeys.RISCV64.Derived c.derive (MessageDecrypt.RISCV64.handshakeAddress linked) l q i j p s t ys) :
      Audit c i (.child .derive) s (.derive ys) t
  | decrypt {s t ys k q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .openMessage s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i k)
      (proj : Projection p l c.openLayout s (c.openCPU s))
      (entry : MessageDecrypt.RISCV64.NativeEntry c.openLayout c.openRAM c.openCopy linked (c.openCPU s) s
        (packetList i c.offset) i.header (readKey k) 1304)
      (path : MessageDecrypt.RISCV64.WholeRun c.openLayout c.openRAM linked (c.openCPU s)
        (packetList i c.offset) i.header (readKey k) 1304 s (fun _ => none) 0 ys t)
      (limit : ∃ n ≤ MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header,
        MessageDecrypt.RISCV64.RetirementPath c.openLayout c.openRAM s
          (MessageDecrypt.RISCV64.peerSpan (fun _ => none) 0 n) t)
      (safe : MessageDecrypt.RISCV64.BoundedAccess
        (MessageDecrypt.RISCV64.parentScope linked (c.openCPU s) (packetList i c.offset) 1304) ys) :
      Audit c i (.child .openMessage) s (.decrypt ys) t
  | put {s t ys q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .put s)
      (work : q.work = l.scratch.base)
      (data : Cache l i (ramView p s))
      (entry : SessionPut.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .put)))
      (path : SessionPut.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .put)) s t ys)
      (limit : ys.length ≤ 155945) :
      Audit c i (.child .put) s (.put ys) t
  | add {s t ys q} {r : ENRDecode.CheckedRecord}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s)
      (work : q.work = l.scratch.base)
      (good : ENRDecode.reference 10240 i.record = .checked r)
      (entry : NodeAdd.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .add)) r.record)
      (path : NodeAdd.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .add)) s t ys)
      (limit : ys.length ≤ OnAddNode.Target.riscv64.nodeSteps) :
      Audit c i (.child .add) s (.add ys) t
  | dispatch {s t ys j q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .dispatch s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i j) (valid : authenticated i j)
      (entry : HandleMessage.RISCV64.Boundary (c.handler i j s) (plaintext i j) 24)
      (path : HandleMessage.RISCV64.Execution (c.handler i j s) (plaintext i j) 24 ys t)
      (limit : HandleMessage.RISCV64.Budget (c.handler i j s) (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) s l 24
        (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList))
        (ys.map HandleMessage.RISCV64.Event.steps).sum)
      (safe : HandleMessage.RISCV64.Protected (c.handler i j s) (plaintext i j) 24 ys t)
      (settled : HandleMessage.RISCV64.Settlement (c.handler i j s) (plaintext i j) 24 ys t) :
      Audit c i (.child .dispatch) s (.dispatch ys) t

abbrev Segment (c : Driver p linked l code d b initial) (i : Input) := Block (Step c i) (Audit c i)
abbrev Done (c : Driver p linked l code d b initial) (i : Input) := Complete (Step c i) (Audit c i)

theorem native_segment {ops} (path : BodyReplay (MessageDecrypt.RISCV64.handshakeAddress linked) (link initial) s ops t)
      (frame : OnMessagePacket.RISCV64.NativeFrame p initial s t ops) :
    Segment c i [.native ops] s t := by
  refine Block.single (.native path rfl) (.native path frame) ?_
  intro e v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.RISCV64
