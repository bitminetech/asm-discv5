import ImportedProofs.Discv5OnHandshake.ARM64VerifyEntry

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

open Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess)
open Discv5.Hash.ARM64 (stationary)

theorem verify_run (v : l.Valid d) (arch : l.isa = .arm64)
    (bound : j < 32) (source : src.Bounded) (call : AtChild base l q .verify s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (host : SignatureHost l k s) (data : VerifyData l i j src s.mem) :
    ∃ (c : Invocation k) (t : State) (trace : List InstructionObservation),
      c.cpu = s ∧ inputs c.cpu = identity i j src ∧
      c.Scheduled (stationary (callScope k c.cpu)) 0 trace t ∧
      ScheduledResult k s t ∧ trace.length ≤ instructionBudget ∧
      (∀ e ∈ trace, CallAccess (callScope k s) (observedAccessEvent e)) ∧
      Resume base l q .verify t ∧ fixedRegs t = fixedRegs s ∧
      OnHandshake.VerifyResult l i j src s.mem t.mem (t.readReg64 .x0) := by
  have args := signature_args call work state slot peer
  have area := verify_areas v bound source
  let c := signatureInvocation v call args area host
  have input := args.native data
  obtain ⟨t,trace,path,done,steps,first,grants⟩ :=
    c.entry.scheduledResult c.digest c.verifier c.continuationApart (stationary _) 0
  have res : ScheduledResult k s t := done
  have abi : Back s t := ⟨res.continuation,res.stack,res.live,res.saved 11,res.saved 4,
    res.saved 2,res.saved 3,res.saved 6,res.saved 5⟩
  have dst := args.regions.2.2.2.2
  have sys := res.platform
  refine ⟨c,t,trace,rfl,input,⟨path,res.continuation,first⟩,res,steps,grants,abi.resume arch call,
    Prod.ext sys.vectors (Prod.ext sys.fpsr (Prod.ext sys.threadPointer (sys.regs 18 rfl))),
    ?_,?_,?_,?_⟩
  · rw [res.status,input]
  · intro b test
    rw [← dst,res.word,published,input,test]; rfl
  · intro bad a ha
    rw [← input] at bad
    rw [← dst] at ha
    exact read8_of_cell _ (res.invalid bad a ha)
  · intro a keep miss
    have frame : ¬(callScope k s).exclusive a → t.mem.cells a = s.mem.cells a :=
      (OnAddNode.ARM64.retained path).2.2 a
    apply read8_of_cell
    apply frame
    rintro (st|hit)
    · exact retained_outside (depth := 2144) v (by decide) call.sp keep st
    · rw [dst] at hit
      exact miss hit

end Discv5.IDVerify.ARM64
