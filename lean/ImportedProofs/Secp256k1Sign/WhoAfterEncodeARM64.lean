import ImportedProofs.Secp256k1Sign.WhoEncoderTraceARM64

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

def SavedBytes (s v : State) :=
  ∀ b < 96, v.mem.read8 (s.sp - 96 + BitVec.ofNat 64 b) =
    (frameMem s 96).read8 (s.sp - 96 + BitVec.ofNat 64 b)

attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes

def afterEncoding (l : LinkLayout) (v : State) := runDecoded (block l (.test .encoded)) v

structure AtSend (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (v : State) : Prop where
  active : Sending s i j v
  pc : v.pc = s.pc + 496
  queue : PacketEncode.SameBytes i.mem v.mem i.layout.actions
  saved : SavedBytes s v
  sealed : ∃ out, PacketEncode.reference (OnWhoareyou.packet i j pt keys sig) = .ok out ∧
    Sealed i keys out v.mem

theorem AtEncoder.advance (h : AtEncoder l s i j pt keys sig t)
    (input : i.Valid) (pending : waiting i = some j)
    (arch : i.layout.isa = .arm64) (stack : i.layout.childSP = s.sp - 96)
    (restore : Restored t v)
    (result : Outcome (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) t v) :
    AtSend s i j pt keys sig (afterEncoding l v) := by
  obtain ⟨active,ip,queue,sealed⟩ := h.call.leave h.kept.valid input pending h.data restore result
  refine ⟨active,ip,h.kept.queue.trans queue,?_,sealed⟩
  obtain ⟨status,_,effect⟩ := result
  have pos : v.pc = s.pc + 492 := restore.1.trans h.call.back
  have own : i.layout.own = 96 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 0 := by
    rw [SendMessage.Layout.linkBytes,arch]
    rfl
  intro b hb
  have kept := encoder_saved h.kept.valid effect b (by omega) (by omega)
  rw [stack] at kept
  rw [afterEncoding,encoded_check l v s.pc pos]
  exact kept.trans (read8_of_cell _ (h.kept.saved b hb))

theorem encoded_events (l : LinkLayout) (s : State) :
    decodedEvents (block l (.test .encoded)) s =
      [observation s.pc (afterEncoding l s).pc s.sp (afterEncoding l s).sp] := rfl

theorem AtEncoder.branch (x : AtEncoder l s i j pt keys sig t)
    (y : AtEncoder l u k j qt keys' sig' z) (one : Restored t v) (two : Restored z w)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp)
    (a : AtSend s i j pt keys sig (afterEncoding l v))
    (b : AtSend u k j qt keys' sig' (afterEncoding l w)) :
    decodedEvents (block l (.test .encoded)) v = decodedEvents (block l (.test .encoded)) w := by
  have left : v.pc = s.pc + 492 := one.1.trans x.call.back
  have right : w.pc = u.pc + 492 := two.1.trans y.call.back
  rw [encoded_events,encoded_events,a.pc,b.pc,left,right,a.active.stack,b.active.stack,
    one.2.1,two.2.1,x.call.stack,y.call.stack,pc,sp]

end Discv5.OnWhoareyou.ARM64
