import ImportedProofs.Discv5OnMessagePacket.RISCV64Preserved
import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenUnique
import ImportedProofs.Discv5OnMessagePacket.RISCV64Minted
import ImportedProofs.Discv5OnMessagePacket.RISCV64Sent
import ImportedProofs.Discv5OnMessagePacket.RISCV64Handled
import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)

/-- Linked addresses and adapter data for the exact child calls. -/
structure Driver (p : Placement) (linked : LinkedImage) (l : Layout) (code : Word → Prop)
    (d : SendMessage.Input) (b : HandleMessage.Directory) (initial : Machine) where
  offset : Nat
  openLayout : TranslatedMemory
  openRAM : Word → Prop
  openCPU : Machine → CPU
  openCopy : Discv5.Copy.RISCV64.Placement
  mintLayout : TranslatedMemory
  mintRAM : Word → Prop
  mintCPU : Machine → CPU
  mintCopy : Discv5.Copy.RISCV64.Placement
  mintStore : Discv5.StoreBE.RISCV64.Placement
  sender : SendWhoareyou.RISCV64.Program
  sendCPU : Machine → CPU
  handler : ∀ (j : Nat) (s : Machine), HandleMessage.RISCV64.Driver p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d j) b s

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

def route (linked : LinkedImage) (l : Layout) (initial : Machine) : Route Access :=
  ⟨beginTrace (MessageDecrypt.RISCV64.callerAddress linked) initial,callTrace (MessageDecrypt.RISCV64.callerAddress linked),noSessionTrace (MessageDecrypt.RISCV64.callerAddress linked),badTagTrace (MessageDecrypt.RISCV64.callerAddress linked),
    fun k => updateEvents (MessageDecrypt.RISCV64.callerAddress linked) l.scratch.base (l.slot k).base,
    [observed initial (sitePC (MessageDecrypt.RISCV64.callerAddress linked) 37) (siteAt 37)],keepSlotTrace (MessageDecrypt.RISCV64.callerAddress linked) ++ hasSlotTrace (MessageDecrypt.RISCV64.callerAddress linked),
    exitTrace initial (MessageDecrypt.RISCV64.callerAddress linked)⟩

inductive Event where
  | native (ops : List Access)
  | session (ops : List SessionFind.RISCV64.Access)
  | decrypt (ops : List Crypto.RISCV64.Access)
  | dispatch (ops : List HandleMessage.RISCV64.Event)
  | scan (ops : List ChallengeFind.RISCV64.Access)
  | create (ops : List instruction)
  | send (ops : SendWhoareyou.RISCV64.Observation)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

inductive Step (c : Driver p linked l code d b initial) (i : Input) :
    Part Access → Machine → Event → Machine → Prop where
  | native {s t ops actual}
      (path : BodyReplay (MessageDecrypt.RISCV64.callerAddress linked) (link initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) :
      Step c i (.native ops) s (.native actual) t
  | session {s t ys}
      (path : SessionFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)) s t ys) :
      Step c i .session s (.session ys) t
  | decrypt {s t ys k}
      (path : MessageDecrypt.RISCV64.WholeRun c.openLayout c.openRAM linked (c.openCPU s)
        (packetList i c.offset) i.header (i.readKey k) 1304 s (fun _ => none) 0 ys t) :
      Step c i (.decrypt k) s (.decrypt ys) t
  | dispatch {s t ys j}
      (path : HandleMessage.RISCV64.Execution (c.handler j s) (plaintext i j) 24 ys t) :
      Step c i (.dispatch j) s (.dispatch ys) t
  | scan {s t ys} {pass : Pass}
      (path : ChallengeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)) s t ys) :
      Step c i (.scan pass) s (.scan ys) t
  | create {s t ys j} (path : ChallengeNew.RISCV64.CompletedCall (layout := c.mintLayout) (ordinary := c.mintRAM)
        (fun _ => none) (c.mintCPU s) s t ys) :
      Step c i (.create j) s (.create ys) t
  | send {s t ys j issue}
      (path : SendWhoareyou.RISCV64.Execution (SendWhoareyou.RISCV64.serial c.sender)
        (c.sendCPU s) i.capacity (outgoing i j issue) s t ys) :
      Step c i (.send j issue) s (.send ys) t

def Execution (c : Driver p linked l code d b initial) (i : Input) :=
  Chain (Step c i) ((route linked l initial).parts i) initial

end Discv5.OnMessagePacket.RISCV64
