import ImportedProofs.Discv5OnMessagePacket.RISCV64Progress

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
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)
open SendMessage.RISCV64 (Mapping)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

/-- Program images, grants, resource mappings and public layout information
    are supplied by the deployment. The protocol data and child arguments
    are separate obligations of the caller. -/
structure Host (c : Driver p linked l code d b initial) (i : Input) : Prop where
  platform : Platform c i
  session : ∀ s, Visited c i s → AtChild (MessageDecrypt.RISCV64.callerAddress linked) l 0 .session s →
    ∃ text, SendMessage.CodeSeparate l text ∧
      SendMessage.RISCV64.FindHost l text p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)) s
  scan : ∀ s (pass : Pass), Visited c i s → AtChild (MessageDecrypt.RISCV64.callerAddress linked) l 0 pass.port s →
    ChallengeFind.RISCV64.PacketHost l p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port))
  decryptEven : (sitePC (MessageDecrypt.RISCV64.callerAddress linked) (resumeSite .decrypt)).toNat % 2 = 0
  decrypt : ∀ s k, Visited c i s → OnMessagePacket.session i = some k →
    AtChild (MessageDecrypt.RISCV64.callerAddress linked) l (located l i) .decrypt s →
    Projection p l c.openLayout s (c.openCPU s) ∧
    MessageDecrypt.RISCV64.OpenHost linked (c.openCPU s) l k (packetList i c.offset) ∧
    Reseed.RISCV64.PeerPlatform c.openLayout c.openRAM s (c.openCPU s) ∧
    MessageDecrypt.RISCV64.CopyDeployment c.openLayout c.openRAM c.openCopy linked (c.openCPU s) s ∧
    (∀ q, c.openLayout.observed q →
      (MessageDecrypt.RISCV64.parentScope linked (c.openCPU s) (packetList i c.offset) 1304).protected q) ∧
    (∀ q, l.plaintext.Contains q → c.openLayout.observed q) ∧
    (∀ q, Retained l q → ¬l.plaintext.Contains q → ¬c.openRAM (p.physical q))
  stamp : ∀ s j, Visited c i s → OnMessagePacket.session i = some j →
    s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) 32) →
    Mapping p (Retained l) ((l.slot j).base+64) ∧
    (∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+24)) ∧
    (∀ t, Kept s t → t.mem = s.mem →
      OrdinaryWordWrite t ((l.slot j).base+64) (p.physical ((l.slot j).base+64))) ∧
    ((l.slot j).base+64).toNat % 8 = 0
  jump : ∀ s, Visited c i s → s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) (resumeSite .dispatch)) →
    (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC (MessageDecrypt.RISCV64.callerAddress linked) 37)) =
      .ok true (put s .nextPC (fallPC (MessageDecrypt.RISCV64.callerAddress linked) 37))
  mint : ∀ s j, Visited c i s → j < 32 →
    AtChild (MessageDecrypt.RISCV64.callerAddress linked) l (challengeSlot l j).base .create s →
    Projection p l c.mintLayout s (c.mintCPU s) ∧
    (∀ q, Retained l q → c.mintLayout.observed q) ∧
    ChallengeNew.RISCV64.PacketHost l c.mintLayout c.mintRAM p c.mintCopy c.mintStore linked (c.mintCPU s) s
  sendTarget : (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .send)) = c.sender.base
  sendPlace : c.sender.place = p
  send : ∀ s j, Visited c i s → j < 32 →
    AtChild (MessageDecrypt.RISCV64.callerAddress linked) l (challengeSlot l j).base .send s →
    Projection c.sender.place l c.sender.layout s (c.sendCPU s) ∧
    (∀ q, Retained l q → ∀ a, SendWhoareyou.RISCV64.Writable (c.sendCPU s) i.capacity a →
      c.sender.layout.backing a = c.sender.place.physical q → q = a) ∧
    SendWhoareyou.RISCV64.PacketHost l c.sender (c.sendCPU s) s i.capacity
  held : ∀ q, (OnMessagePacket.saves l).Contains q → code q
  dispatch : ∀ s j, Visited c i s → OnMessagePacket.session i = some j → authenticated i j →
    AtChild (MessageDecrypt.RISCV64.callerAddress linked) l 0 .dispatch s →
    HandleMessage.RISCV64.PacketHost p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code s ∧
    HandleMessage.RISCV64.RunHost (c.handler j s) (plaintext i j) 24

structure Boundary (c : Driver p linked l code d b initial) (i : Input) : Prop where
  valid : l.Valid d
  arch : l.isa = .riscv64
  reply : l.origin = .reply
  peer : PeerTable i d
  udp : i.endpoint.wellFormed
  clock : d.now = i.now
  capacity : d.capacity = i.capacity
  used : d.used = i.used
  decoded : Nonempty (Decoded i)
  encrypted : Encrypted l i c.offset (ramView p initial)
  ingress : Ingress l i d (ramView p initial)
  directory : DirectoryAt l d b (ramView p initial) i
  host : Host c i

end Discv5.OnMessagePacket.RISCV64
