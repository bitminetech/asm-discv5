import ImportedProofs.Discv5OnHandshake.ARM64Limits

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

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


open Discv5.Bucket.ARM64 (pushed)

/-- Deployment and permission facts at reachable instructions. Child arguments,
    protocol bytes and all branch outcomes are proved by the caller. -/
structure Host (c : Driver l code d b initial) (i : Input) : Prop where
  platform : Platform c i
  start : (pushed initial 6).mem.canRead (l.scratch.base+8) 8 = true
  reads : ∀ s, Visited c i s → s.mem.canRead (l.scratch.base+352) 8 = true ∧
    s.mem.canRead (l.scratch.base+11016) 8 = true
  reserve : ∀ s q, Visited c i s → Positioned initial l q 19 s →
    s.mem.canWrite (arena l).base 8 = true
  consume : ∀ s q j, Visited c i s → j < 32 → Positioned initial l q (resumeSite .put) s →
    s.mem.canWrite (marker l j).base 8 = true
  nodeEven : (sitePC initial.pc (resumeSite .node)).toNat % 4 = 0
  openEven : (sitePC initial.pc (resumeSite .openMessage)).toNat % 4 = 0
  arenaSep : ∀ z < 8, ¬(callerCode initial).Contains ((arena l).base + BitVec.ofNat 64 z)
  markerSep : ∀ j < 32, ∀ z < 8, ¬(callerCode initial).Contains ((marker l j).base + BitVec.ofNat 64 z)
  scan : ∀ s q, Visited c i s → AtChild initial.pc l q .probe s →
    ChallengeFind.ARM64.PacketHost l s
  decode : ∀ s q, Visited c i s → AtChild initial.pc l q .decode s →
    Nonempty (RecordHost l initial.pc (deployment l initial.pc c.record) s)
  compare : ∀ s q, Visited c i s → AtChild initial.pc l q .equal s →
    IdHost l s
  node : ∀ s q, Visited c i s → AtChild initial.pc l q .node s →
    ∃ text, NodeFind.ARM64.RequestEndHost text s ∧
      ∀ a, text a → ¬l.stack.Contains a
  signature : ∀ s q, Visited c i s → AtChild initial.pc l q .verify s →
    IDVerify.ARM64.SignatureHost l c.signature s
  copy : ∀ s q (side : Party), Visited c i s → AtChild initial.pc l q side.port s →
    CopyHost initial.pc l side s
  keys : ∀ s q, Visited c i s → AtChild initial.pc l q .derive s →
    ∃ g, DeriveKeys.ARM64.KeyHost c.derive s g
  images : MessageDecrypt.ARM64.ImageLayout
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .openMessage))
        c.decryptCopy c.gcm c.decryptCalls)
        (sitePC initial.pc (resumeSite .openMessage))
  decrypt : ∀ s q, Visited c i s → AtChild initial.pc l q .openMessage s →
    MessageDecrypt.ARM64.HandshakeOpenHost (childPC initial.pc (targetChild .openMessage))
      c.decryptCopy c.gcm c.decryptCalls s l
  put : ∀ s q, Visited c i s → AtChild initial.pc l q .put s →
    ∃ text, PutHost l (childPC initial.pc (targetChild .put)) (sitePC initial.pc (resumeSite .put)) s text
  add : ∀ s q, Visited c i s → AtChild initial.pc l q .add s →
    OnAddNode.Handshake.ARM64.AddHost (route l i) s
  held : ∀ q, (OnMessagePacket.saves l).Contains q → code q
  dispatch : ∀ s q j, Visited c i s → UsesKey i j → authenticated i j →
    AtChild initial.pc l q .dispatch s →
    HandleMessage.ARM64.PacketHost l code s ∧
    HandleMessage.ARM64.RunHost (c.handler i j s) (plaintext i j) 24

end Discv5.OnHandshake.ARM64
