import ImportedProofs.Secp256k1Sign.WhoEncoderTraceX86_64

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

def afterEncoding (l : LinkLayout) (v : Cpu) := execute (block l (.test .encoded)) v

structure AtSend (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (v : Cpu) : Prop where
  active : Sending s i j v
  pc : v.rip = s.rip + 530
  kept : Intact s i v
  sealed : ∃ out, PacketEncode.reference (OnWhoareyou.packet i j pt keys sig) = .ok out ∧
    Sealed i keys out (byteView v.mem)

theorem AtEncoder.advance (h : AtEncoder l s i j pt keys sig t)
    (input : i.Valid) (pending : waiting i = some j)
    (arch : i.layout.isa = .x86_64) (stack : i.layout.childSP = s.regs.rsp - 64)
    (exitPC : canonical (s.rip + 593) = true) (restore : Restored t v)
    (result : Outcome (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) t v) :
    AtSend s i j pt keys sig (afterEncoding l v) := by
  obtain ⟨active,ip,queue,sealed⟩ := h.call.leave h.kept.valid input pending h.data exitPC restore result
  refine ⟨active,ip,⟨h.kept.valid,h.kept.free,h.kept.actions,h.kept.queue.trans queue,?_⟩,sealed⟩
  obtain ⟨status,_,effect⟩ := result
  have pos : v.rip = s.rip + 525 := restore.1.trans h.call.back
  have own : i.layout.own = 72 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 8 := by
    rw [SendMessage.Layout.linkBytes,arch]
    rfl
  intro b hb
  have kept := encoder_saved h.kept.valid effect (16+b) (by omega) (by omega)
  have addr : i.layout.childSP + BitVec.ofNat 64 (16+b) = savedBase s + BitVec.ofNat 64 b := by
    rw [stack,BitVec.ofNat_add]
    change _ = s.regs.rsp - 48#64 + _
    bv_omega
  rw [addr,byteView_read,byteView_read] at kept
  have mem := (encoded_check l v s.rip restore.2.2.1 pos exitPC).2.2.2.1
  rw [afterEncoding,mem]
  exact kept.trans (h.kept.saved b hb)

theorem encoded_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.test .encoded)) s =
      [(s.rip,checkStatus,[]),(s.rip + 3,⟨.jcc .ne 63,2⟩,[])] := by
  change parentTrace [checkStatus,⟨.jcc .ne 63,2⟩] s = _
  rw [parentTrace,checkStatus,step_test_reg_reg .q .rax .rax live]
  rfl

theorem AtEncoder.branch (x : AtEncoder l s i j pt keys sig t)
    (y : AtEncoder l u k j qt keys' sig' z) (one : Restored t v) (two : Restored z w)
    (pc : s.rip = u.rip) :
    parentTrace (block l (.test .encoded)) v = parentTrace (block l (.test .encoded)) w := by
  have left : v.rip = s.rip + 525 := one.1.trans x.call.back
  have right : w.rip = u.rip + 525 := two.1.trans y.call.back
  rw [encoded_events _ _ one.2.2.1,encoded_events _ _ two.2.2.1,left,right,pc]

end Discv5.OnWhoareyou.X86_64
