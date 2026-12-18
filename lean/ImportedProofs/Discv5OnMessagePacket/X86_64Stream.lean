import ImportedProofs.Discv5OnMessagePacket.X86_64Preserved
import ImportedProofs.Discv5OnMessagePacket.X86_64OpenUnique
import ImportedProofs.Discv5OnMessagePacket.X86_64MintPrice
import ImportedProofs.Discv5OnMessagePacket.X86_64Sent
import ImportedProofs.Discv5OnMessagePacket.X86_64Handled
import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)

/-- Linked addresses and adapter data for the exact child calls. -/
structure Driver (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop)
    (d : SendMessage.Input) (b : HandleMessage.Directory) (initial : Cpu) where
  offset : Nat
  findAuthority : SessionFind.X86_64.Authority
  scanAuthority : ChallengeFind.X86_64.Authority
  decryptCopy : Word
  gcm : Word
  copyWord : UInt32
  gcmWord : UInt32
  openAuthority : Crypto.Baseline.Authority
  sha : Word
  shaWord : UInt32
  mintAuthority : Crypto.Baseline.Authority
  sender : SendWhoareyou.X86_64.Program
  sendAuthority : Crypto.Baseline.Authority
  handler : ∀ (j : Nat) (s : Cpu), HandleMessage.X86_64.Driver auth l code (refreshed d j) b s

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

def route (l : Layout) (initial : Cpu) : Route Access :=
  ⟨beginTrace initial,callTrace initial.rip l,noSessionTrace initial.rip,badTagTrace initial.rip,
    fun k => updateEvents initial.rip l.scratch.base (l.slot k).base,
    [event initial.rip 28],keepSlotTrace initial.rip ++ hasSlotTrace initial.rip,
    finishTrace initial⟩

inductive Event where
  | native (ops : List Access)
  | session (ops : List SessionFind.X86_64.Access)
  | decrypt (ops : List Crypto.X86_64.Event)
  | dispatch (ops : List HandleMessage.X86_64.Event)
  | scan (ops : List ChallengeFind.X86_64.Access)
  | create (ops : List ChallengeNew.X86_64.PublicEvent)
  | send (ops : List SendWhoareyou.X86_64.NativeEvent)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

inductive Step (c : Driver auth l code d b initial) (i : Input) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {s t ops actual}
      (path : Replay initial.rip (continuation initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) :
      Step c i (.native ops) s (.native actual) t
  | session {s t ys}
      (path : SessionFind.X86_64.Completed s t ys) :
      Step c i .session s (.session ys) t
  | decrypt {s t ys k}
      (path : Crypto.X86_64.Linked.LinkedReplay
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .decrypt))
          c.decryptCopy c.gcm c.copyWord c.gcmWord) c.openAuthority s ys t)
      (ret : t.rip = sitePC initial.rip (resumeSite .decrypt)) :
      Step c i (.decrypt k) s (.decrypt ys) t
  | dispatch {s t ys j}
      (path : HandleMessage.X86_64.Execution (c.handler j s) (plaintext i j) 24 ys t) :
      Step c i (.dispatch j) s (.dispatch ys) t
  | scan {s t ys} {pass : Pass}
      (path : ChallengeFind.X86_64.Completed s t ys) :
      Step c i (.scan pass) s (.scan ys) t
  | create {s t ys j} (path : ChallengeNew.X86_64.Completed s c.sha c.shaWord t ys) :
      Step c i (.create j) s (.create ys) t
  | send {s t ys j issue}
      (path : SendWhoareyou.X86_64.Serial c.sender i.capacity s t ys) :
      Step c i (.send j issue) s (.send ys) t

def Execution (c : Driver auth l code d b initial) (i : Input) :=
  Chain (Step c i) ((route l initial).parts i) initial

end Discv5.OnMessagePacket.X86_64
