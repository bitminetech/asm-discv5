import ImportedProofs.Discv5OnHandshake.ARM64Plan
import ImportedProofs.Discv5OnHandshake.ARM64Probe
import ImportedProofs.Discv5OnHandshake.ARM64RecordRun
import ImportedProofs.Discv5OnHandshake.ARM64IdPair
import ImportedProofs.Discv5OnHandshake.ARM64NodeRun
import ImportedProofs.Discv5OnHandshake.ARM64VerifyPair
import ImportedProofs.Discv5OnHandshake.ARM64KeyPair
import ImportedProofs.Discv5OnHandshake.ARM64Opening
import ImportedProofs.Discv5OnHandshake.ARM64PutPair
import ImportedProofs.Discv5OnHandshake.ARM64Install
import ImportedProofs.Discv5OnHandshake.ARM64AddRun
import ImportedProofs.Discv5OnHandshake.ARM64Deliver
import ImportedProofs.Discv5OnHandshake.ARM64Unique
import ImportedProofs.Discv5OnHandshake.Chosen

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

/-- Linked addresses and adapter data for the exact child calls. -/
structure Driver (l : Layout) (code : Word → Prop)
    (d : SendMessage.Input) (b : HandleMessage.Directory) (initial : State) where
  offset : Nat
  record : OnAddNode.ARM64.Binding
  signature : IDVerify.ARM64.LinkLayout
  derive : DeriveKeys.ARM64.LinkLayout
  decryptCopy : Word
  gcm : Word
  decryptCalls : MessageDecrypt.ARM64.CallWords
  handler : ∀ (i : Input) (k : SessionKeys) (s : State), HandleMessage.ARM64.Driver l code (updated d i k) b s

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

inductive Event where
  | native (ops : List Access)
  | probe (ops : List ChallengeFind.ARM64.Access)
  | decode (ops : List InstructionObservation)
  | equal (ops : List Model.ByteEqual.ARM64.Observation)
  | node (ops : List NodeFind.ARM64.Access)
  | verify (ops : List InstructionObservation)
  | copy (ops : List Discv5.Copy.ARM64.Observation)
  | derive (ops : List InstructionObservation)
  | decrypt (ops : List InstructionObservation)
  | put (ops : List SessionPut.ARM64.Access)
  | add (ops : List NodeAdd.ARM64.Event)
  | dispatch (ops : List HandleMessage.ARM64.Event)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

inductive Step (c : Driver l code d b initial) (i : Input) :
    Part Access → State → Event → State → Prop where
  | native {s t ops actual}
      (path : Replay initial.pc (continuation initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) :
      Step c i (.native ops) s (.native actual) t
  | probe {s t ys}
      (path : ChallengeFind.ARM64.Completed s t ys) :
      Step c i (.child .probe) s (.probe ys) t
  | decode {s t ys} (x : ENRDecode.ARM64.Invocation (deployment l initial.pc c.record))
      (entryState : x.cpu = s)
      (path : x.Scheduled (Discv5.Hash.ARM64.stationary (deployment l initial.pc c.record).scope) 0 ys t) :
      Step c i (.child .decode) s (.decode ys) t
  | equal {s t ys}
      (path : Requirements.ByteEqual.ARM64.Completed s t ys) :
      Step c i (.child .equal) s (.equal ys) t
  | node {s t ys}
      (path : NodeFind.ARM64.Completed s t ys) :
      Step c i (.child .node) s (.node ys) t
  | verify {s t ys} (x : IDVerify.ARM64.Invocation c.signature)
      (entryState : x.cpu = s)
      (path : x.Scheduled (Discv5.Hash.ARM64.stationary (IDVerify.ARM64.callScope c.signature x.cpu)) 0 ys t) :
      Step c i (.child .verify) s (.verify ys) t
  | sender {s t ys}
      (path : Discv5.Copy.ARM64.Completed s t ys) :
      Step c i (.child .sender) s (.copy ys) t
  | recipient {s t ys}
      (path : Discv5.Copy.ARM64.Completed s t ys) :
      Step c i (.child .recipient) s (.copy ys) t
  | derive {s t ys}
      (path : Discv5.Hash.ARM64.ScheduledPath (DeriveKeys.ARM64.program s.pc c.derive)
        (Discv5.Hash.ARM64.stationary (DeriveKeys.ARM64.scope c.derive s)) 0 s ys t)
      (ret : t.pc = s.readReg64 .lr)
      (first : ∀ e ∈ ys, e.pc ≠ s.readReg64 .lr) :
      Step c i (.child .derive) s (.derive ys) t
  | decrypt {s t ys}
      (path : Crypto.ARM64.Linked.LinkedExecution
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .openMessage))
          c.decryptCopy c.gcm c.decryptCalls) s ys t)
      (ret : t.pc = sitePC initial.pc (resumeSite .openMessage)) :
      Step c i (.child .openMessage) s (.decrypt ys) t
  | put {s t ys}
      (path : SessionPut.ExpectedARM64.Completed (childPC initial.pc (targetChild .put)) (sitePC initial.pc (resumeSite .put)) s t ys) :
      Step c i (.child .put) s (.put ys) t
  | add {s t ys}
      (path : NodeAdd.ARM64.Completed s t ys) :
      Step c i (.child .add) s (.add ys) t
  | dispatch {s t ys k}
      (selected : UsesKey i k)
      (path : HandleMessage.ARM64.Execution (c.handler i k s) (plaintext i k) 24 ys t) :
      Step c i (.child .dispatch) s (.dispatch ys) t

def Execution (c : Driver l code d b initial) (i : Input) :=
  Chain (Step c i) ((plan l initial).parts i) initial

end Discv5.OnHandshake.ARM64
