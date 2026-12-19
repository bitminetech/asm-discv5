import ImportedProofs.Discv5OnHandshake.X86_64Plan
import ImportedProofs.Discv5OnHandshake.X86_64Probe
import ImportedProofs.Discv5OnHandshake.X86_64RecordRun
import ImportedProofs.Discv5OnHandshake.X86_64IdPair
import ImportedProofs.Discv5OnHandshake.X86_64NodeRun
import ImportedProofs.Discv5OnHandshake.X86_64VerifyPair
import ImportedProofs.Discv5OnHandshake.X86_64KeyPair
import ImportedProofs.Discv5OnHandshake.X86_64Opening
import ImportedProofs.Discv5OnHandshake.X86_64PutPair
import ImportedProofs.Discv5OnHandshake.X86_64Install
import ImportedProofs.Discv5OnHandshake.X86_64AddRun
import ImportedProofs.Discv5OnHandshake.X86_64Deliver
import ImportedProofs.Discv5OnHandshake.X86_64Unique
import ImportedProofs.Discv5OnHandshake.Chosen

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


/-- Linked addresses and adapter data for the exact child calls. -/
structure Driver (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop)
    (d : SendMessage.Input) (b : HandleMessage.Directory) (initial : Cpu) where
  offset : Nat
  record : ENRDecode.X86_64.LinkLayout
  signature : IDVerify.X86_64.LinkLayout
  derive : DeriveKeys.X86_64.LinkLayout
  scanAuthority : ChallengeFind.X86_64.Authority
  decryptCopy : Word
  gcm : Word
  copyWord : UInt32
  gcmWord : UInt32
  openAuthority : Crypto.Baseline.Authority
  handler : ∀ (i : Input) (k : SessionKeys) (s : Cpu), HandleMessage.X86_64.Driver auth l code (updated d i k) b s

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

inductive Event where
  | native (ops : List Access)
  | probe (ops : List ChallengeFind.X86_64.Access)
  | decode (ops : List ENRDecode.X86_64.Observation)
  | equal (ops : List (Fin 14))
  | node (ops : List NodeFind.X86_64.Access)
  | verify (ops : List IDVerify.X86_64.InstructionObservation)
  | copy (ops : List Discv5.Copy.X86_64.Observation)
  | derive (ops : List DeriveKeys.X86_64.InstructionObservation)
  | decrypt (ops : List Crypto.X86_64.Event)
  | put (ops : List SessionPut.X86_64.Access)
  | add (ops : List NodeAdd.X86_64.Access)
  | dispatch (ops : List HandleMessage.X86_64.Event)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

inductive Step (c : Driver auth l code d b initial) (i : Input) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {s t ops actual}
      (path : Replay initial.rip (continuation initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) :
      Step c i (.native ops) s (.native actual) t
  | probe {s t ys}
      (path : ChallengeFind.X86_64.Completed s t ys) :
      Step c i (.child .probe) s (.probe ys) t
  | decode {s t ys} (x : ENRDecode.X86_64.Invocation (deployment l initial.rip c.record))
      (entryState : x.cpu = s)
      (path : x.Completed ys t) :
      Step c i (.child .decode) s (.decode ys) t
  | equal {s t ys}
      (path : Requirements.ByteEqual.X86_64.Completed s t ys) :
      Step c i (.child .equal) s (.equal ys) t
  | node {s t ys}
      (path : NodeFind.X86_64.Completed s t ys) :
      Step c i (.child .node) s (.node ys) t
  | verify {s t ys addr} (x : IDVerify.X86_64.Invocation c.signature addr)
      (entryState : x.cpu = s)
      (path : x.Scheduled (MessageDecrypt.X86_64.noPeer x.outer) 0 ys t) :
      Step c i (.child .verify) s (.verify ys) t
  | sender {s t ys}
      (path : Discv5.Copy.X86_64.Completed s t ys) :
      Step c i (.child .sender) s (.copy ys) t
  | recipient {s t ys}
      (path : Discv5.Copy.X86_64.Completed s t ys) :
      Step c i (.child .recipient) s (.copy ys) t
  | derive {s t ys} (x : DeriveKeys.X86_64.Invocation c.derive)
      (entryState : x.cpu = s)
      (path : x.Scheduled (MessageDecrypt.X86_64.noPeer (DeriveKeys.X86_64.scope c.derive x.cpu)) 0 ys t) :
      Step c i (.child .derive) s (.derive ys) t
  | decrypt {s t ys}
      (path : Crypto.X86_64.Linked.LinkedReplay
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .openMessage))
          c.decryptCopy c.gcm c.copyWord c.gcmWord) c.openAuthority s ys t)
      (ret : t.rip = sitePC initial.rip (resumeSite .openMessage)) :
      Step c i (.child .openMessage) s (.decrypt ys) t
  | put {s t ys}
      (path : SessionPut.ExpectedX86_64.Completed (sitePC initial.rip (resumeSite .put)) s t ys) :
      Step c i (.child .put) s (.put ys) t
  | add {s t ys}
      (path : NodeAdd.X86_64.Completed s t ys) :
      Step c i (.child .add) s (.add ys) t
  | dispatch {s t ys k}
      (selected : UsesKey i k)
      (path : HandleMessage.X86_64.Execution (c.handler i k s) (plaintext i k) 24 ys t) :
      Step c i (.child .dispatch) s (.dispatch ys) t

def Execution (c : Driver auth l code d b initial) (i : Input) :=
  Chain (Step c i) ((plan l initial).parts i) initial

end Discv5.OnHandshake.X86_64
