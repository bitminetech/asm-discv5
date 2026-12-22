import ImportedProofs.Discv5OnHandshake.RISCV64Limits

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


open Discv5.Bucket.RISCV64 (pushState OrdinaryWordWrite)
open OnMessagePacket (Retained)
open Discv5.Reseed.RISCV64 (PeerPlatform)

/-- Deployment and permission facts at reachable instructions. Child arguments,
    protocol bytes and all branch outcomes are proved by the caller. -/
structure Host (c : Driver p linked l code d b initial) (i : Input) : Prop where
  platform : Platform c i
  start : ∀ t, Kept (pushState p initial (MessageDecrypt.RISCV64.handshakeAddress linked) 13) t →
    t.mem = (pushState p initial (MessageDecrypt.RISCV64.handshakeAddress linked) 13).mem →
    Ready p t (MessageDecrypt.RISCV64.handshakeAddress linked) (link initial) ∧ WordRead p t (l.scratch.base+8)
  reads : ∀ s, Visited c i s → ∀ t, Kept s t → t.mem = s.mem →
    WordRead p t (l.scratch.base+352) ∧ WordRead p t (l.scratch.base+11016)
  arenaMap : WordMapping l p (arena l).base
  reserve : ∀ s q, Visited c i s → Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q 26 s →
    ∀ t, Kept s t → t.mem = s.mem → OrdinaryWordWrite t (arena l).base (p.physical (arena l).base)
  markerMap : ∀ j < 32, WordMapping l p (marker l j).base
  consume : ∀ s q j, Visited c i s → j < 32 → Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .put) s →
    OrdinaryWordWrite (put s .nextPC (fallPC (MessageDecrypt.RISCV64.handshakeAddress linked) 112)) (marker l j).base (p.physical (marker l j).base)
  copyMapSafe : NoAlias l p
  decoderMap : ∀ a b, Retained l a → writable l b → p.physical a = p.physical b → a = b
  decodeEven : (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .decode)).toNat % 2 = 0
  deriveEven : (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .derive)) &&& ~~~(1#64) = (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .derive))
  openEven : (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .openMessage)).toNat % 2 = 0
  scan : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .probe s →
    ChallengeFind.RISCV64.PacketHost l p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .probe))
  decode : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .decode s →
    Nonempty (RecordHost l p c.record s)
  compare : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .equal s →
    IdHost p l s
  nodeSaved : ∀ s q, Visited c i s →
    AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .node s →
    ∀ k < 13, ∃ value, savedGpr s k = some value
  node : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .node s →
    ∃ text, NodeFind.RISCV64.RequestEndHost text p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .node)) ∧
      ∀ a, text a → ¬l.stack.Contains a
  signature : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .verify s →
    ∃ cpu, ∃ h : IDVerify.RISCV64.SignatureHost l p c.signature s cpu, h.ordinary = c.signatureRAM s
  copy : ∀ s q (side : Party), Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q side.port s →
    CopyHost (MessageDecrypt.RISCV64.handshakeAddress linked) l side (copyMap p) s
  keys : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .derive s →
    ∃ (w : DeriveKeys.RISCV64.World) (place : Discv5.Copy.RISCV64.Placement), w.entered = s ∧
      DeriveKeys.RISCV64.KeyHost c.derive w p place l
  decrypt : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .openMessage s →
    Projection p l c.openLayout s (c.openCPU s) ∧
    MessageDecrypt.RISCV64.HandshakeOpenHost linked (c.openCPU s) l (packetList i c.offset) ∧
    PeerPlatform c.openLayout c.openRAM s (c.openCPU s) ∧
    MessageDecrypt.RISCV64.CopyDeployment c.openLayout c.openRAM c.openCopy linked (c.openCPU s) s ∧
    (∀ q, c.openLayout.observed q →
      (MessageDecrypt.RISCV64.parentScope linked (c.openCPU s) (packetList i c.offset) 1304).protected q) ∧
    (∀ q, l.plaintext.Contains q → c.openLayout.observed q) ∧
    (∀ q, Retained l q → ¬l.plaintext.Contains q → ¬c.openRAM (p.physical q))
  put : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .put s →
    PutHost p s l (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .put)) (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .put))
  add : ∀ s q, Visited c i s → AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s →
    OnAddNode.Handshake.RISCV64.AddHost (route l i) p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .add))
  held : ∀ q, (OnMessagePacket.saves l).Contains q → code q
  dispatch : ∀ s q j, Visited c i s → UsesKey i j → authenticated i j →
    AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .dispatch s →
    HandleMessage.RISCV64.PacketHost p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code s ∧
    HandleMessage.RISCV64.RunHost (c.handler i j s) (plaintext i j) 24

end Discv5.OnHandshake.RISCV64
