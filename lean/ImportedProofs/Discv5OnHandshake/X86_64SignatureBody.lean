import ImportedProofs.Discv5OnHandshake.X86_64SignatureSites

namespace Discv5.IDVerify.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Discv5.Copy.X86_64 (Observation)
open MessageDecrypt.X86_64 (noPeer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {a b : Authority} {o p : BorrowScope} {base stop : Val} {s t u : Cpu}
  {m n i j : Nat} {layout : LinkLayout} {part : Piece} {xs ys : List InstructionObservation}
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1Verify.X86_64 (FullRoutine fullFamily routineOffset image_address
  image_fits RegisterFlags)

open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.Imported.Secp256k1Verify.X86_64 (Entry scope)
open private verifier_addr_linked from Proofs.Discv5IDVerifyX86VerifierDeterministic

set_option maxHeartbeats 5000000 in
theorem linked_verifier_idle {s start a b : Cpu} {authority otherGrant : Authority}
    {events other : List Event}
    (whereAt : s.rip = base + BitVec.ofInt 64 (verifyOffset layout))
    (entry : Entry s authority) (rights : ScopedAuthority (scope s) authority)
    (known : VerifyCode s.rip start)
    (left : LinkedSchedule (fullFamily s.rip) authority (noPeer o) m start events a)
    (right : LinkedSchedule (fullFamily s.rip) otherGrant (noPeer p) n start other b)
    (leftStops : ImagePC base 181 a.rip) (rightStops : ImagePC base 181 b.rip) :
    events = other ∧ a = b := by
  induction left generalizing n b other with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | @step _ _ _ r _ _ _ _ hit =>
      rw [whereAt] at hit
      exact (outside_child (layout := layout) (r := r) leftStops hit).elim
  | @step tick start finish r i tail data live fetched form observed grants rest ih =>
    cases right with
    | nil =>
      rw [whereAt] at fetched
      exact (outside_child (layout := layout) (r := r) rightStops fetched).elim
    | @step _ _ _ q j next otherData _ fetchedOther form' observed' _ restOther =>
      let nextCPU := start
      have code : VerifyCode s.rip nextCPU := known
      cases verifier_fetch_unique code fetched fetchedOther
      cases verifier_observation code fetched fetchedOther form form' observed observed'
      have sameObserved : (fullFamily s.rip).observes r nextCPU i = some data :=
        ((fullFamily s.rip).observes_overlay r start _ i).trans observed
      obtain ⟨effect, writes, memory, _⟩ :=
        (fullFamily s.rip).memory_effect form nextCPU nextCPU.mem data live sameObserved (fun _ _ => rfl)
      have survives : VerifyCode s.rip (X86.step i nextCPU) := by
        intro image off fits
        let p := (fullFamily s.rip).address image + BitVec.ofNat 64 off
        have inside := verifier_addr_linked entry image off fits
        have outside : ¬effect.touches p := by
          intro written
          obtain ⟨access, seen, byte⟩ := writes p written
          have grant := (grants.2 access seen p byte.2).2
          rw [if_pos byte.1] at grant
          rcases rights.write p grant with stack | output
          · exact entry.stackCode p ⟨stack, inside⟩
          · exact entry.outputCode p ⟨output, inside⟩
        exact (congrArg UInt8.ofBitVec ((congrArg (fun x : Mem => x.read p) memory).trans
          (effect.frame _ _ outside))).trans (code image off fits)
      obtain ⟨rfl,rfl⟩ := ih survives restOther leftStops rightStops
      exact ⟨rfl,rfl⟩

end Discv5.IDVerify.X86_64
