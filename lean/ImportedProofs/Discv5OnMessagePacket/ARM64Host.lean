import ImportedProofs.Discv5OnMessagePacket.ARM64Progress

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


variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

/-- Program images, grants, resource mappings and public layout information
    are supplied by the deployment. The protocol data and child arguments
    are separate obligations of the caller. -/
structure Host (c : Driver l code d b initial) (i : Input) : Prop where
  platform : Platform c i
  session : ∀ s, Visited c i s → AtChild initial.pc l 0 .session s →
    ∃ text, SendMessage.CodeSeparate l text ∧
      SendMessage.ARM64.FindHost l text s
  scan : ∀ s (pass : Pass), Visited c i s → AtChild initial.pc l 0 pass.port s →
    ChallengeFind.ARM64.PacketHost l s
  images : MessageDecrypt.ARM64.ImageLayout
    (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .decrypt)) c.decryptCopy c.gcm c.decryptCalls)
    (sitePC initial.pc (resumeSite .decrypt))
  decryptEven : (sitePC initial.pc (resumeSite .decrypt)).toNat % 4 = 0
  decrypt : ∀ s k, Visited c i s → OnMessagePacket.session i = some k →
    AtChild initial.pc l (located l i) .decrypt s →
    MessageDecrypt.ARM64.OpenHost (childPC initial.pc (targetChild .decrypt)) c.decryptCopy c.gcm c.decryptCalls s l k
  stamp : ∀ s j, Visited c i s → OnMessagePacket.session i = some j → Cursor initial 23 s →
    s.mem.canRead (l.scratch.base+24) 8 = true ∧ s.mem.canWrite ((l.slot j).base+64) 8 = true ∧
    ∀ z < 8, ¬(callerCode initial).Contains ((l.slot j).base+64 + BitVec.ofNat 64 z)
  mint : ∀ s j, Visited c i s → j < 32 →
    AtChild initial.pc l (challengeSlot l j).base .create s →
    ChallengeNew.ARM64.PacketHost l s c.sha c.randomCalls
  send : ∀ s j, Visited c i s → j < 32 →
    AtChild initial.pc l (challengeSlot l j).base .send s →
    SendWhoareyou.ARM64.PacketHost l s c.sendCopy c.ctr c.queue c.sendCalls
  held : ∀ q, (OnMessagePacket.saves l).Contains q → code q
  dispatch : ∀ s j, Visited c i s → OnMessagePacket.session i = some j → authenticated i j →
    AtChild initial.pc l 0 .dispatch s →
    HandleMessage.ARM64.PacketHost l code s ∧
    HandleMessage.ARM64.RunHost (c.handler j s) (plaintext i j) 24

structure Boundary (c : Driver l code d b initial) (i : Input) : Prop where
  valid : l.Valid d
  arch : l.isa = .arm64
  reply : l.origin = .reply
  peer : PeerTable i d
  udp : i.endpoint.wellFormed
  clock : d.now = i.now
  capacity : d.capacity = i.capacity
  used : d.used = i.used
  decoded : Nonempty (Decoded i)
  encrypted : Encrypted l i c.offset initial.mem
  ingress : Ingress l i d initial.mem
  directory : DirectoryAt l d b initial.mem i
  host : Host c i

end Discv5.OnMessagePacket.ARM64
