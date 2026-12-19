import ImportedProofs.Discv5OnHandshake.VerifyData
import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5PacketEncode.ARM64Platform
import Equal.Discv5IDVerifyARM64

namespace Discv5.IDVerify.ARM64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.ARM64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.ARM64 (fixedRegs)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Arm64
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : State} {k : LinkLayout}

structure SignatureArgs (l : Layout) (j : Nat) (src : Source) (s : State) : Prop where
  key : s.readReg64 .x0 = staticKey l src
  challenge : s.readReg64 .x1 = (keyBuffers l j).challenge
  header : s.readReg64 .x2 = (decodedHeader l).base
  dest : s.readReg64 .x3 = l.sourceId.base
  out : s.readReg64 .x4 = (verdict l).base

theorem signature_args (call : AtChild base l q .verify s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src) :
    SignatureArgs l j src s := by
  have args := call.args.2
  change [some (s.readReg64 .x0), some (s.readReg64 .x1), some (s.readReg64 .x2), some (s.readReg64 .x3), some (s.readReg64 .x4)] =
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
    (data : VerifyData l i j src s.mem) :
    inputs s = identity i j src := by
  apply OnHandshake.from_octets data
  · simp only [inputs,readVector_octets,a.key]
  · simp only [inputs,readVector_octets,a.challenge]
  · simp only [inputs,readVector_octets,a.header]
  · simp only [inputs,readVector_octets,a.dest]

end Discv5.IDVerify.ARM64
