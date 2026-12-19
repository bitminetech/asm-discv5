import ImportedProofs.Discv5OnHandshake.VerifyData
import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5PacketEncode.RISCV64Platform
import Equal.Discv5IDVerifyRISCV64

namespace Discv5.IDVerify.RISCV64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.RISCV64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : CPU} {k : LinkLayout} {t : Machine} {p : Placement}

structure SignatureArgs (l : Layout) (j : Nat) (src : Source) (s : CPU) : Prop where
  key : s.reg 10 = staticKey l src
  challenge : s.reg 11 = (keyBuffers l j).challenge
  header : s.reg 12 = (decodedHeader l).base
  dest : s.reg 13 = l.sourceId.base
  out : s.reg 14 = (verdict l).base

theorem signature_args (call : AtChild base l q .verify t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src) (regs : RegistersAgree t s) :
    SignatureArgs l j src s := by
  have args := call.args.2
  change [t.regs.get? .x10, t.regs.get? .x11, t.regs.get? .x12, t.regs.get? .x13, t.regs.get? .x14] =
    [some q.key, some (q.slot + 72), some (q.work + 136), some (q.state + 72), some (q.work + 11016)] at args
  have eq10 : (t.regs.get? .x10).map id = some (s.reg 10) := regs.gprs 10
  simp only [Option.map_id,id_eq] at eq10
  have eq11 : (t.regs.get? .x11).map id = some (s.reg 11) := regs.gprs 11
  simp only [Option.map_id,id_eq] at eq11
  have eq12 : (t.regs.get? .x12).map id = some (s.reg 12) := regs.gprs 12
  simp only [Option.map_id,id_eq] at eq12
  have eq13 : (t.regs.get? .x13).map id = some (s.reg 13) := regs.gprs 13
  simp only [Option.map_id,id_eq] at eq13
  have eq14 : (t.regs.get? .x14).map id = some (s.reg 14) := regs.gprs 14
  simp only [Option.map_id,id_eq] at eq14
  rw [eq10,eq11,eq12,eq13,eq14] at args
  simp only [List.cons.injEq,Option.some.injEq,and_true,work,state,slot,peer] at args
  exact ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2⟩

theorem SignatureArgs.regions (a : SignatureArgs l j src s) :
    callerKey s = staticRegion l src ∧ callerChallenge s = (keyBuffers l j).salt ∧
    callerHeader s = decodedHeader l ∧ callerDestination s = l.sourceId ∧ output s = verdict l := by
  unfold callerKey callerChallenge callerHeader callerDestination output
  rw [a.key,a.challenge,a.header,a.dest,a.out]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem SignatureArgs.native (a : SignatureArgs l j src s)
    (data : VerifyData l i j src s.mem) :
    inputs s = identity i j src := by
  apply OnHandshake.from_octets data
  · rw [caller_key_bytes,a.key]
  · rw [caller_challenge_bytes,a.challenge]
  · rw [← a.header]
    simp [inputs,inputBytes,callerHeader]
  · rw [caller_destination_bytes,a.dest]

end Discv5.IDVerify.RISCV64
