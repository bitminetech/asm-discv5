import ImportedProofs.Discv5OnMessagePacket.RISCV64Footprint
import ImportedProofs.Discv5OnMessagePacket.RISCV64Stream
import ImportedProofs.Discv5OnMessagePacket.Block
import Proofs.Discv5OnMessagePacketRISCV64Unique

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


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

inductive Audit (c : Driver p linked l code d b initial) (i : Input) :
    Part Access → Machine → Event → Machine → Prop where
  | native {s t ops} (path : BodyReplay (MessageDecrypt.RISCV64.callerAddress linked) (link initial) s ops t)
      (frame : OnMessagePacket.RISCV64.NativeFrame p initial s t ops) :
      Audit c i (.native ops) s (.native ops) t
  | session {s t ys}
      (entry : SessionFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)))
      (path : SessionFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)) s t ys)
      (limit : ys.length ≤ 153382)
      (safe : ∀ e ∈ ys, SessionFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)) e) :
      Audit c i .session s (.session ys) t
  | decrypt {s t ys k}
      (call : AtChild (MessageDecrypt.RISCV64.callerAddress linked) l (located l i) .decrypt s)
      (proj : Projection p l c.openLayout s (c.openCPU s))
      (entry : MessageDecrypt.RISCV64.NativeEntry c.openLayout c.openRAM c.openCopy linked (c.openCPU s) s
        (packetList i c.offset) i.header (i.readKey k) 1304)
      (path : MessageDecrypt.RISCV64.WholeRun c.openLayout c.openRAM linked (c.openCPU s)
        (packetList i c.offset) i.header (i.readKey k) 1304 s (fun _ => none) 0 ys t)
      (limit : ∃ n ≤ MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header,
        MessageDecrypt.RISCV64.RetirementPath c.openLayout c.openRAM s
          (MessageDecrypt.RISCV64.peerSpan (fun _ => none) 0 n) t)
      (safe : MessageDecrypt.RISCV64.BoundedAccess
        (MessageDecrypt.RISCV64.parentScope linked (c.openCPU s) (packetList i c.offset) 1304) ys) :
      Audit c i (.decrypt k) s (.decrypt ys) t
  | dispatch {s t ys j}
      (entry : HandleMessage.RISCV64.Boundary (c.handler j s) (plaintext i j) 24)
      (path : HandleMessage.RISCV64.Execution (c.handler j s) (plaintext i j) 24 ys t)
      (limit : HandleMessage.RISCV64.Budget (c.handler j s) (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) s l 24
        (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList))
        (ys.map HandleMessage.RISCV64.Event.steps).sum)
      (safe : HandleMessage.RISCV64.Protected (c.handler j s) (plaintext i j) 24 ys t)
      (settled : HandleMessage.RISCV64.Settlement (c.handler j s) (plaintext i j) 24 ys t) :
      Audit c i (.dispatch j) s (.dispatch ys) t
  | scan {s t ys} {pass : Pass}
      (entry : ChallengeFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)))
      (path : ChallengeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)) s t ys)
      (limit : ys.length ≤ 20000)
      (safe : ∀ e ∈ ys, ChallengeFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)) e) :
      Audit c i (.scan pass) s (.scan ys) t
  | create {s t ys j}
      (entry : ChallengeNew.RISCV64.Context c.mintLayout c.mintRAM p c.mintCopy c.mintStore linked (c.mintCPU s) s)
      (path : ChallengeNew.RISCV64.CompletedCall (layout := c.mintLayout) (ordinary := c.mintRAM)
        (fun _ => none) (c.mintCPU s) s t ys)
      (limit : ys.length ≤ ChallengeNew.RISCV64.budget)
      (safe : ∀ v (r : ChallengeNew.RISCV64.Recording (layout := c.mintLayout) (ordinary := c.mintRAM)
        (fun _ => none) p c.mintCopy c.mintStore linked (c.mintCPU s) s t ys v), ChallengeNew.RISCV64.Safe r) :
      Audit c i (.create j) s (.create ys) t
  | send {s t ys j issue}
      (entry : SendWhoareyou.RISCV64.Entry c.sender (c.sendCPU s) s i.capacity (outgoing i j issue))
      (path : SendWhoareyou.RISCV64.Execution (SendWhoareyou.RISCV64.serial c.sender)
        (c.sendCPU s) i.capacity (outgoing i j issue) s t ys)
      (limit : ys.length ≤ SendWhoareyou.RISCV64.stepBound)
      (safe : SendWhoareyou.RISCV64.Safe c.sender (c.sendCPU s) i.capacity ys) :
      Audit c i (.send j issue) s (.send ys) t

abbrev Segment (c : Driver p linked l code d b initial) (i : Input) := Block (Step c i) (Audit c i)
abbrev Done (c : Driver p linked l code d b initial) (i : Input) := Complete (Step c i) (Audit c i)

theorem native_segment {ops} (path : BodyReplay (MessageDecrypt.RISCV64.callerAddress linked) (link initial) s ops t)
      (frame : OnMessagePacket.RISCV64.NativeFrame p initial s t ops) :
    Segment c i [.native ops] s t := by
  refine Block.single (.native path rfl) (.native path frame) ?_
  intro e v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket.RISCV64
