import ImportedProofs.Discv5MessageDecrypt.X86_64.Open
import ImportedProofs.Discv5OnHandshake.X86_64VerifyHost
import ImportedProofs.Discv5OnHandshake.VerifyResult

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

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (Environment savedReg Event platformState)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open AES128GHASH.RV64 (octets)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.Copy.X86_64 (ImageLoaded)

open MessageDecrypt.X86_64 (noPeer)
open Crypto.Baseline (CallAccess)

theorem verify_run (v : l.Valid d) (arch : l.isa = .x86_64)
    (bound : j < 32) (source : src.Bounded) (call : AtChild base l q .verify s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (host : SignatureHost l k s) (data : VerifyData l i j src (byteView s.mem)) :
    ∃ (c : Invocation k s.rip) (t : Cpu) (trace : List InstructionObservation),
      c.cpu = s ∧ inputs c.cpu = identity i j src ∧
      c.Scheduled (noPeer c.outer) 0 trace t ∧
      Complete s t ∧ trace.length ≤ instructionBudget ∧
      (∀ e ∈ trace, CallAccess host.outer (InstructionObservation.access e)) ∧
      Resume base l q .verify t ∧ fixedRegs t = fixedRegs s ∧
      OnHandshake.VerifyResult l i j src (byteView s.mem) (byteView t.mem) t.regs.rax := by
  have args := signature_args call work state slot peer
  have area := verify_areas v bound source
  let c := signatureInvocation v call args area host
  have input := args.native data
  obtain ⟨t,trace,run⟩ := observed_invocation (env := noPeer c.outer) (tick := 0)
    c.loader.copies c.loader.hashCaller c.loader.hashLoader c.loader.verifyCaller
    c.loader.verifyLoader c.loader.resident c.loader.result
  have res : Complete s t := run.result
  have abi : Back s t := ⟨res.pc,res.stack,res.alive,res.saved 5,res.saved 2,
    res.saved 0,res.saved 1,res.saved 4,res.saved 3⟩
  refine ⟨c,t,trace,rfl,input,⟨run,run.first_return c.continuationApart⟩,res,run.budget,
    run.access,abi.resume arch call,res.platform,?_,?_,?_,?_⟩
  · rw [res.status,input]
  · intro b test
    have word := res.output
    rw [Crypto.X86_64.byteView_read64,published,input,test,args.out] at word
    exact word
  · intro bad a ha
    rw [← input] at bad
    rw [← args.regions.2.2.2.2] at ha
    exact res.invalid bad a ha
  · intro a keep miss
    apply run.frame a (host.visible _ (.inl keep))
    intro owned
    rcases host.owned a owned with stack|out
    · exact retained_outside (depth := 2064) v (by decide) call.sp keep stack
    · exact miss out

end Discv5.IDVerify.X86_64
