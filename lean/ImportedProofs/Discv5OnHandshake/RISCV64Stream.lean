import ImportedProofs.Discv5OnHandshake.RISCV64Plan
import ImportedProofs.Discv5OnHandshake.RISCV64Probe
import ImportedProofs.Discv5OnHandshake.RISCV64RecordRun
import ImportedProofs.Discv5OnHandshake.RISCV64IdPair
import ImportedProofs.Discv5OnHandshake.RISCV64NodeRun
import ImportedProofs.Discv5OnHandshake.RISCV64VerifyPair
import ImportedProofs.Discv5OnHandshake.RISCV64KeyPair
import ImportedProofs.Discv5OnHandshake.RISCV64Opening
import ImportedProofs.Discv5OnHandshake.RISCV64PutPair
import ImportedProofs.Discv5OnHandshake.RISCV64Install
import ImportedProofs.Discv5OnHandshake.RISCV64AddRun
import ImportedProofs.Discv5OnHandshake.RISCV64Deliver
import ImportedProofs.Discv5OnHandshake.RISCV64Unique
import ImportedProofs.Discv5OnHandshake.Chosen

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

/-- Linked addresses and adapter data for the exact child calls. -/
structure Driver (p : Placement) (linked : LinkedImage) (l : Layout) (code : Word → Prop)
    (d : SendMessage.Input) (b : HandleMessage.Directory) (initial : Machine) where
  offset : Nat
  record : ENRDecode.RISCV64.LinkedImage
  signature : IDVerify.RISCV64.LinkLayout
  /-- The physical RAM grant selected at the signature call site. -/
  signatureRAM : Machine → Word → Prop
  derive : DeriveKeys.RISCV64.LinkLayout
  openLayout : TranslatedMemory
  openRAM : Word → Prop
  openCPU : Machine → CPU
  openCopy : Discv5.Copy.RISCV64.Placement
  handler : ∀ (i : Input) (k : SessionKeys) (s : Machine), HandleMessage.RISCV64.Driver p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i k) b s

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

inductive Event where
  | native (ops : List Access)
  | probe (ops : List ChallengeFind.RISCV64.Access)
  /-- Uninstrumented Sail retirements. The audit supplies the full decoder trace. -/
  | decode (steps : Nat)
  | equal (ops : List Model.ByteEqual.RISCV64.Observation)
  | node (ops : List NodeFind.RISCV64.Access)
  | verify (ops : List Crypto.RISCV64.Access) (count : Nat)
  | copy (ops : List Discv5.Copy.RISCV64.Access)
  | derive (ops : DeriveKeys.RISCV64.Log)
  | decrypt (ops : List Crypto.RISCV64.Access)
  | put (ops : List SessionPut.RISCV64.Access)
  | add (ops : List Access)
  | dispatch (ops : List HandleMessage.RISCV64.Event)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

inductive Step (c : Driver p linked l code d b initial) (i : Input) :
    Part Access → Machine → Event → Machine → Prop where
  | native {s t ops actual}
      (path : BodyReplay (MessageDecrypt.RISCV64.handshakeAddress linked) (link initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) :
      Step c i (.native ops) s (.native actual) t
  | probe {s t ys}
      (path : ChallengeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe)) s t ys) :
      Step c i (.child .probe) s (.probe ys) t
  | decode {s t n}
      (path : ENRDecode.RISCV64.Retired
        (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .decode)) s n t)
      (returned : t.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .decode))) :
      Step c i (.child .decode) s (.decode n) t
  | equal {s t ys}
      (path : Requirements.ByteEqual.RISCV64.Completed s t ys) :
      Step c i (.child .equal) s (.equal ys) t
  | node {s t ys}
      (path : NodeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)) s t ys) :
      Step c i (.child .node) s (.node ys) t
  | verify {s t ys count out} (x : IDVerify.RISCV64.Invocation c.signature)
      (entryState : x.entered = s)
      (mapping : ∃ h : IDVerify.RISCV64.SignatureHost l p c.signature s x.cpu, x.layout = h.memory ∧ x.ordinary = c.signatureRAM s)
      (path : x.Scheduled (fun _ => none) 0 ys count t out) :
      Step c i (.child .verify) s (.verify ys count) t
  | sender {s t ys}
      (path : Discv5.Copy.RISCV64.Call (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .sender)) s t ys) :
      Step c i (.child .sender) s (.copy ys) t
  | recipient {s t ys}
      (path : Discv5.Copy.RISCV64.Call (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .recipient)) s t ys) :
      Step c i (.child .recipient) s (.copy ys) t
  | derive {s t} {ys : DeriveKeys.RISCV64.Log} (x : DeriveKeys.RISCV64.Invocation c.derive)
      (entryState : x.world.entered = s)
      (view : DeriveKeys.RISCV64.inputs x.cpu =
        (DeriveKeys.RISCV64.buffers x.cpu).input (PacketEncode.RISCV64.ramView p s))
      (path : x.Scheduled (fun _ => none) 0 ys.steps t)
      (log : x.Recorded (fun _ => none) 0 ys.steps t ys) :
      Step c i (.child .derive) s (.derive ys) t
  | decrypt {s t ys k}
      (selected : UsesKey i k)
      (path : MessageDecrypt.RISCV64.WholeRun c.openLayout c.openRAM linked (c.openCPU s)
        (packetList i c.offset) i.header (readKey k) 1304 s (fun _ => none) 0 ys t) :
      Step c i (.child .openMessage) s (.decrypt ys) t
  | put {s t ys}
      (path : SessionPut.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .put)) s t ys) :
      Step c i (.child .put) s (.put ys) t
  | add {s t ys}
      (path : NodeAdd.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .add)) s t ys) :
      Step c i (.child .add) s (.add ys) t
  | dispatch {s t ys k}
      (selected : UsesKey i k)
      (path : HandleMessage.RISCV64.Execution (c.handler i k s) (plaintext i k) 24 ys t) :
      Step c i (.child .dispatch) s (.dispatch ys) t

def Execution (c : Driver p linked l code d b initial) (i : Input) :=
  Chain (Step c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial

end Discv5.OnHandshake.RISCV64
