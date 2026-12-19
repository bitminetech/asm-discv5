import ImportedProofs.Discv5OnHandshake.VerifyData
import ImportedProofs.Discv5OnHandshake.X86_64Back
import ImportedProofs.Discv5PacketEncode.X86_64Platform
import Equal.Discv5IDVerifyX86_64

namespace Discv5.IDVerify.X86_64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.X86_64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.X86_64 (fixedRegs)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open X86
open Crypto.X86_64 (byteView)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : Cpu} {k : LinkLayout}

structure SignatureArgs (l : Layout) (j : Nat) (src : Source) (s : Cpu) : Prop where
  key : s.regs.get .rdi = staticKey l src
  challenge : s.regs.get .rsi = (keyBuffers l j).challenge
  header : s.regs.get .rdx = (decodedHeader l).base
  dest : s.regs.get .rcx = l.sourceId.base
  out : s.regs.get .r8 = (verdict l).base

theorem signature_args (call : AtChild base l q .verify s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src) :
    SignatureArgs l j src s := by
  have args := call.args.2
  change [some (s.regs.get .rdi), some (s.regs.get .rsi), some (s.regs.get .rdx), some (s.regs.get .rcx), some (s.regs.get .r8)] =
    [some q.key, some (q.slot + 72), some (q.work + 136), some (q.state + 72), some (q.work + 11016)] at args
  simp only [List.cons.injEq,Option.some.injEq,and_true,work,state,slot,peer] at args
  exact ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2⟩

theorem SignatureArgs.regions (a : SignatureArgs l j src s) :
    callerKey s = staticRegion l src ∧ callerChallenge s = (keyBuffers l j).salt ∧
    callerHeader s = decodedHeader l ∧ callerDestination s = l.sourceId ∧ output s = verdict l := by
  unfold callerKey callerChallenge callerHeader callerDestination output
  rw [a.key,a.challenge,a.header,a.dest,a.out]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem SignatureArgs.native (a : SignatureArgs l j src s)
    (data : VerifyData l i j src (byteView s.mem)) :
    inputs s = identity i j src := by
  apply OnHandshake.from_octets data
  · rw [caller_key_bytes,a.key]
  · rw [caller_challenge_bytes,a.challenge]
  · simp [inputs,inputBytes,callerHeader,a.header]
  · rw [caller_destination_bytes,a.dest]

end Discv5.IDVerify.X86_64
