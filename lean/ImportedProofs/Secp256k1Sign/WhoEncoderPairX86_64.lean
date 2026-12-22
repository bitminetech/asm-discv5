import ImportedProofs.Secp256k1Sign.WhoAfterEncodeX86_64

import ImportedProofs.Secp256k1Sign.WhoEncoderStack

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view)
open Discv5.RecordBuild.X86_64 (parent_append)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 3600000

variable {l : LinkLayout} {a b : Authority} {s t u z : Cpu} {i k : Input}
    {xs : List RequestFind.X86_64.Access}


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_imm from ImportedProofs.Secp256k1Sign.WhoDrawX86_64

variable {pt qt : Vector UInt8 33} {sig sig' : ByteArray}


variable {v w : Cpu} {code : Crypto.Baseline.Address → Prop}

open PacketEncode.X86_64 (Restored Outcome)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.Baseline (Address)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (byteView_read)

attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes


open Discv5.PacketEncode.X86_64 (Children CallWords Peer Entry Execution checkTrace instructionBound)

theorem AtEncoder.pair (x : AtEncoder l s i j pt keys sig t)
    (y : AtEncoder l u k j qt keys' sig' z)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : EncoderPublic i k j)
    (arch : i.layout.isa = .x86_64) (top : i.layout.childSP = s.regs.rsp - 64)
    (exitPC : canonical (s.rip + 593) = true)
    (p : Children) (calls : CallWords) (g : Copy.X86_64.Grants) (auth : Crypto.Baseline.Authority)
    (a b : Peer (PacketEncode.packetScope (encoder i j) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (m n : Nat)
    (first : Entry p calls g auth (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) t)
    (second : Entry p calls g auth (encoder k j) k.layout.frame (OnWhoareyou.packet k j qt keys' sig')
      (SendMessage.encoderLoan k.layout code) z) :
    ∃ xs ys v w,
      Execution p calls g auth (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) a m t xs v ∧
      Execution p calls g auth (encoder i j) i.layout.frame (OnWhoareyou.packet k j qt keys' sig') (SendMessage.encoderLoan i.layout code) b n z ys w ∧
      AtSend s i j pt keys sig (afterEncoding l v) ∧ AtSend u k j qt keys' sig' (afterEncoding l w) ∧
      xs.steps (checkTrace (encoder i j) t (OnWhoareyou.packet i j pt keys sig)).length ≤ instructionBound (OnWhoareyou.packet i j pt keys sig) ∧
      ys.steps (checkTrace (encoder i j) z (OnWhoareyou.packet k j qt keys' sig')).length ≤ instructionBound (OnWhoareyou.packet k j qt keys' sig') ∧
      xs.observe i.layout.frame (checkTrace (encoder i j) t (OnWhoareyou.packet i j pt keys sig)) =
        ys.observe i.layout.frame (checkTrace (encoder i j) z (OnWhoareyou.packet k j qt keys' sig')) ∧
      parentTrace (block l (.test .encoded)) v = parentTrace (block l (.test .encoded)) w := by
  rw [← pub.encoder_eq,← pub.layout] at second
  have ip : t.rip = z.rip := by rw [x.call.pc,y.call.pc,pc]
  obtain ⟨xs,ys,v,w,one,two,r1,r2,ok,ok',_,events⟩ :=
    encode_pair p calls g auth _ _ _ _ _ a b m n t z first second ip rfl (pub.message.size pt qt keys keys' sig sig')
  have a1 := x.advance vi wi arch top exitPC r1 ok
  rw [pub.layout] at arch top
  rw [sp] at top
  rw [pub.encoder_eq,pub.layout] at ok'
  rw [pc] at exitPC
  have a2 := y.advance vk wk arch top exitPC r2 ok'
  have eq := _root_.X86_64.discv5_packet_encode.equal
  have b1 := (eq.termination p calls g auth _ _ _ _ a m t first).2.2 xs v one
  have b2 := (eq.termination p calls g auth _ _ _ _ b n z second).2.2 ys w two
  exact ⟨xs,ys,v,w,one,two,a1,a2,b1,b2,events,x.branch y r1 r2 pc⟩

end Discv5.OnWhoareyou.X86_64
