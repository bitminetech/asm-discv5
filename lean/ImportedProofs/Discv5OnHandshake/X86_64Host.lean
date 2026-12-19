import ImportedProofs.Discv5OnHandshake.X86_64Limits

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


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


/-- Deployment and permission facts at reachable instructions. Child arguments,
    protocol bytes and all branch outcomes are proved by the caller. -/
structure Host (c : Driver auth l code d b initial) (i : Input) : Prop where
  platform : Platform c i
  arenaSep : ∀ z < 8, ¬(callerCode initial).Contains ((arena l).base + BitVec.ofNat 64 z)
  markerSep : ∀ j < 32, ∀ z < 8, ¬(callerCode initial).Contains ((marker l j).base + BitVec.ofNat 64 z)
  scan : ∀ s q, Visited c i s → AtChild initial.rip l q .probe s →
    ChallengeFind.X86_64.PacketHost l c.scanAuthority s
  decode : ∀ s q, Visited c i s → AtChild initial.rip l q .decode s →
    Nonempty (RecordHost l initial.rip (deployment l initial.rip c.record) s)
  compare : ∀ s q, Visited c i s → AtChild initial.rip l q .equal s →
    ∃ g, IdHost g l s
  node : ∀ s q, Visited c i s → AtChild initial.rip l q .node s →
    ∃ text g, NodeFind.X86_64.RequestEndHost text g s ∧
      ∀ a, text a → ¬l.stack.Contains a
  signature : ∀ s q, Visited c i s → AtChild initial.rip l q .verify s →
    Nonempty (IDVerify.X86_64.SignatureHost l c.signature s)
  copy : ∀ s q (side : Party), Visited c i s → AtChild initial.rip l q side.port s →
    ∃ g, CopyHost initial.rip l side g s
  keys : ∀ s q, Visited c i s → AtChild initial.rip l q .derive s →
    ∃ g, DeriveKeys.X86_64.KeyHost c.derive s g
  images : MessageDecrypt.X86_64.ImageLayout
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .openMessage))
        c.decryptCopy c.gcm c.copyWord c.gcmWord)
        (sitePC initial.rip (resumeSite .openMessage))
  decrypt : ∀ s q, Visited c i s → AtChild initial.rip l q .openMessage s →
    MessageDecrypt.X86_64.HandshakeOpenHost (childPC initial.rip (targetChild .openMessage))
      c.decryptCopy c.gcm c.copyWord c.gcmWord c.openAuthority s l (packetList i c.offset)
  put : ∀ s q, Visited c i s → AtChild initial.rip l q .put s →
    ∃ g text, PutHost l (sitePC initial.rip (resumeSite .put)) s g text ∧ (SessionPut.X86_64.ownCode s).Valid
  add : ∀ s q, Visited c i s → AtChild initial.rip l q .add s →
    ∃ g, OnAddNode.Handshake.X86_64.AddHost (route l i) g s
  held : ∀ q, (OnMessagePacket.saves l).Contains q → code q
  dispatch : ∀ s q j, Visited c i s → UsesKey i j → authenticated i j →
    AtChild initial.rip l q .dispatch s →
    HandleMessage.X86_64.PacketHost auth l code s ∧
    HandleMessage.X86_64.RunHost (c.handler i j s) (plaintext i j) 24

end Discv5.OnHandshake.X86_64
