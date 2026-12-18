import ImportedProofs.Discv5OnMessagePacket.ARM64Preserved
import ImportedProofs.Discv5OnMessagePacket.ARM64OpenUnique
import ImportedProofs.Discv5OnMessagePacket.ARM64MintPrice
import ImportedProofs.Discv5OnMessagePacket.ARM64Sent
import ImportedProofs.Discv5OnMessagePacket.ARM64Handled
import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)

/-- Linked addresses and adapter data for the exact child calls. -/
structure Driver (l : Layout) (code : Word → Prop)
    (d : SendMessage.Input) (b : HandleMessage.Directory) (initial : State) where
  offset : Nat
  decryptCopy : Word
  gcm : Word
  decryptCalls : MessageDecrypt.ARM64.CallWords
  sha : Word
  randomCalls : Random.ARM64.BranchWords
  sendCopy : Word
  ctr : Word
  queue : Word
  sendCalls : SendWhoareyou.ARM64.CallWords
  handler : ∀ (j : Nat) (s : State), HandleMessage.ARM64.Driver l code (refreshed d j) b s

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

def route (l : Layout) (initial : State) : Route Access :=
  ⟨beginTrace initial,callTrace initial.pc,noSessionTrace initial.pc,badTagTrace initial.pc,
    fun k => updateEvents initial.pc l.scratch.base (l.slot k).base,
    [mark initial.pc 28],keepSlotTrace initial.pc ++ hasSlotTrace initial.pc,
    finishTrace initial⟩

inductive Event where
  | native (ops : List Access)
  | session (ops : List SessionFind.ARM64.Access)
  | decrypt (ops : List InstructionObservation)
  | dispatch (ops : List HandleMessage.ARM64.Event)
  | scan (ops : List ChallengeFind.ARM64.Access)
  | create (ops : List InstructionObservation)
  | send (ops : SendWhoareyou.ARM64.Transcript)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

inductive Step (c : Driver l code d b initial) (i : Input) :
    Part Access → State → Event → State → Prop where
  | native {s t ops actual}
      (path : Replay initial.pc (continuation initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) :
      Step c i (.native ops) s (.native actual) t
  | session {s t ys}
      (path : SessionFind.ARM64.Completed s t ys) :
      Step c i .session s (.session ys) t
  | decrypt {s t ys k}
      (path : Crypto.ARM64.Linked.LinkedExecution
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .decrypt))
          c.decryptCopy c.gcm c.decryptCalls) s ys t)
      (ret : t.pc = sitePC initial.pc (resumeSite .decrypt)) :
      Step c i (.decrypt k) s (.decrypt ys) t
  | dispatch {s t ys j}
      (path : HandleMessage.ARM64.Execution (c.handler j s) (plaintext i j) 24 ys t) :
      Step c i (.dispatch j) s (.dispatch ys) t
  | scan {s t ys} {pass : Pass}
      (path : ChallengeFind.ARM64.Completed s t ys) :
      Step c i (.scan pass) s (.scan ys) t
  | create {s t ys j} (path : ChallengeNew.ARM64.Completed s t ys) :
      Step c i (.create j) s (.create ys) t
  | send {s t ys j issue}
      (path : SendWhoareyou.ARM64.Serial s t c.sendCopy c.ctr c.queue c.sendCalls ys) :
      Step c i (.send j issue) s (.send ys) t

def Execution (c : Driver l code d b initial) (i : Input) :=
  Chain (Step c i) ((route l initial).parts i) initial

end Discv5.OnMessagePacket.ARM64
