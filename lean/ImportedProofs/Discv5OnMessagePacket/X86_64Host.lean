import ImportedProofs.Discv5OnMessagePacket.X86_64Progress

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


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

/-- Program images, grants, resource mappings and public layout information
    are supplied by the deployment. The protocol data and child arguments
    are separate obligations of the caller. -/
structure Host (c : Driver auth l code d b initial) (i : Input) : Prop where
  platform : Platform c i
  session : ∀ s, Visited c i s → AtChild initial.rip l 0 .session s →
    ∃ text, SendMessage.CodeSeparate l text ∧
      SendMessage.X86_64.FindHost l text c.findAuthority s
  scan : ∀ s (pass : Pass), Visited c i s → AtChild initial.rip l 0 pass.port s →
    ChallengeFind.X86_64.PacketHost l c.scanAuthority s
  images : MessageDecrypt.X86_64.ImageLayout
    (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .decrypt)) c.decryptCopy c.gcm c.copyWord c.gcmWord)
    (sitePC initial.rip (resumeSite .decrypt))
  decrypt : ∀ s k, Visited c i s → OnMessagePacket.session i = some k →
    AtChild initial.rip l (located l i) .decrypt s →
    MessageDecrypt.X86_64.OpenHost (childPC initial.rip (targetChild .decrypt)) c.decryptCopy c.gcm c.copyWord c.gcmWord c.openAuthority s l k (packetList i c.offset)
  stamp : ∀ s j, Visited c i s → OnMessagePacket.session i = some j → Cursor initial 23 s →
    ∀ z < 8, ¬(callerCode initial).Contains ((l.slot j).base+64 + BitVec.ofNat 64 z)
  mint : ∀ s j, Visited c i s → j < 32 →
    AtChild initial.rip l (challengeSlot l j).base .create s →
    ChallengeNew.X86_64.PacketHost l s c.sha c.shaWord c.mintAuthority
  sendTarget : (childPC initial.rip (targetChild .send)) = c.sender.base
  links : SendWhoareyou.X86_64.LinkedTexts c.sender
  send : ∀ s j, Visited c i s → j < 32 →
    AtChild initial.rip l (challengeSlot l j).base .send s →
    SendWhoareyou.X86_64.PacketHost l c.sender c.sendAuthority s i.capacity
  held : ∀ q, (OnMessagePacket.saves l).Contains q → code q
  dispatch : ∀ s j, Visited c i s → OnMessagePacket.session i = some j → authenticated i j →
    AtChild initial.rip l 0 .dispatch s →
    HandleMessage.X86_64.PacketHost auth l code s ∧
    HandleMessage.X86_64.RunHost (c.handler j s) (plaintext i j) 24

structure Boundary (c : Driver auth l code d b initial) (i : Input) : Prop where
  valid : l.Valid d
  arch : l.isa = .x86_64
  reply : l.origin = .reply
  peer : PeerTable i d
  udp : i.endpoint.wellFormed
  clock : d.now = i.now
  capacity : d.capacity = i.capacity
  used : d.used = i.used
  decoded : Nonempty (Decoded i)
  encrypted : Encrypted l i c.offset (byteView initial.mem)
  ingress : Ingress l i d (byteView initial.mem)
  directory : DirectoryAt l d b (byteView initial.mem) i
  host : Host c i

end Discv5.OnMessagePacket.X86_64
