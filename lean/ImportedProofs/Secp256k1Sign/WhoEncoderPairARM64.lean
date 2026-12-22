import ImportedProofs.Secp256k1Sign.WhoAfterEncodeARM64

import ImportedProofs.Secp256k1Sign.WhoEncoderStack

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {l : LinkLayout} {s t u z : State} {i k : Input}
    {xs : List RequestFind.ARM64.Access}

open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.RecordChange.ARM64 (linear)


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_word from ImportedProofs.Secp256k1Sign.WhoDrawARM64


open private put_word from ImportedProofs.Secp256k1Sign.WhoPacketARM64
variable {pt qt : Vector UInt8 33} {sig sig' : ByteArray}


variable {v w : State} {code : Address → Prop}

open PacketEncode.ARM64 (Restored Outcome)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (frameMem)

attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes


open Discv5.PacketEncode.ARM64 (Children CallWords Peer Entry Execution checkTrace instructionBound)

theorem AtEncoder.pair (x : AtEncoder l s i j pt keys sig t)
    (y : AtEncoder l u k j qt keys' sig' z)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : EncoderPublic i k j)
    (arch : i.layout.isa = .arm64) (top : i.layout.childSP = s.sp - 96)
    (p : Children) (calls : CallWords)
    (a b : Peer (PacketEncode.packetScope (encoder i j) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (m n : Nat)
    (first : Entry p calls (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) t)
    (second : Entry p calls (encoder k j) k.layout.frame (OnWhoareyou.packet k j qt keys' sig')
      (SendMessage.encoderLoan k.layout code) z) :
    ∃ xs ys v w,
      Execution p calls (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) a m t xs v ∧
      Execution p calls (encoder i j) i.layout.frame (OnWhoareyou.packet k j qt keys' sig') (SendMessage.encoderLoan i.layout code) b n z ys w ∧
      AtSend s i j pt keys sig (afterEncoding l v) ∧ AtSend u k j qt keys' sig' (afterEncoding l w) ∧
      xs.steps (checkTrace p (encoder i j) t (OnWhoareyou.packet i j pt keys sig)).length ≤ instructionBound (OnWhoareyou.packet i j pt keys sig) ∧
      ys.steps (checkTrace p (encoder i j) z (OnWhoareyou.packet k j qt keys' sig')).length ≤ instructionBound (OnWhoareyou.packet k j qt keys' sig') ∧
      xs.observe (checkTrace p (encoder i j) t (OnWhoareyou.packet i j pt keys sig)) =
        ys.observe (checkTrace p (encoder i j) z (OnWhoareyou.packet k j qt keys' sig')) ∧
      decodedEvents (block l (.test .encoded)) v = decodedEvents (block l (.test .encoded)) w := by
  rw [← pub.encoder_eq,← pub.layout] at second
  have ip : t.pc = z.pc := by rw [x.call.pc,y.call.pc,pc]
  obtain ⟨xs,ys,v,w,one,two,r1,r2,ok,ok',_,events⟩ :=
    encode_pair p calls _ _ _ _ _ a b m n t z first second ip rfl (pub.message.size pt qt keys keys' sig sig')
  have a1 := x.advance vi wi arch top r1 ok
  rw [pub.layout] at arch top
  rw [sp] at top
  rw [pub.encoder_eq,pub.layout] at ok'
  have a2 := y.advance vk wk arch top r2 ok'
  have eq := _root_.ARM64.discv5_packet_encode.equal
  have b1 := (eq.termination p calls _ _ _ _ a m t first).2.2 xs v one
  have b2 := (eq.termination p calls _ _ _ _ b n z second).2.2 ys w two
  exact ⟨xs,ys,v,w,one,two,a1,a2,b1,b2,events,x.branch y r1 r2 pc sp a1 a2⟩

end Discv5.OnWhoareyou.ARM64
