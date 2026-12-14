import Proofs.Discv5IDVerifyX86VerifierDecode

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Imported.Secp256k1Verify.X86_64
  (Entry fullFamily FullRoutine routineOffset image_fits image_address linked scope)

def VerifyCode (base : Val) (s : Cpu) : Prop :=
  ∀ r, loaded ((fullFamily base).bytes r) ((fullFamily base).address r) s

theorem verifier_code_from_agreement {s : Cpu} {authority : Authority} {outer : BorrowScope} {memory : Mem}
    (entry : Entry s authority) (held : ∀ p, (scope s).protected p → outer.protected p)
    (agree : KeepsBorrowed outer s.mem.read memory.read) : VerifyCode s.rip {s with mem := memory} := by
  have original : VerifyCode s.rip s := by
    intro r
    cases r with
    | basic part => exact entry.code part
    | flags => exact entry.code .verify
  intro r i within
  exact (congrArg UInt8.ofBitVec (agree _ (held _ (entry.code_within r i within)))).trans (original r i within)

private theorem verifier_addr_linked {s : Cpu} {authority : Authority}
    (entry : Entry s authority) (r : FullRoutine) (i : Nat) (fit : i < byteLength ((fullFamily s.rip).bytes r)) :
    (linked s).Contains ((fullFamily s.rip).address r + BitVec.ofNat 64 i) := by
  have extent := image_fits s.rip r
  rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (linked s) entry.image.extent (routineOffset r + i)
    (by change _ < 0x1998; omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
theorem verifier_first_return_deterministic {s start a b : Cpu} {authority : Authority} {outer : BorrowScope}
    {env : Environment outer} {tick : Nat} {events other : List Event} {stop : Val}
    (entry : Entry s authority) (rights : ScopedAuthority (scope s) authority)
    (held : ∀ p, (scope s).protected p → outer.protected p)
    (known : VerifyCode s.rip start)
    (left : LinkedSchedule (fullFamily s.rip) authority env tick start events a)
    (right : LinkedSchedule (fullFamily s.rip) authority env tick start other b)
    (leftStops : a.rip = stop) (rightStops : b.rip = stop)
    (leftFirst : ∀ e ∈ events, e.1 ≠ stop) (rightFirst : ∀ e ∈ other, e.1 ≠ stop) :
    events.length = other.length ∧ a = b := by
  induction left generalizing b other with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | step => exact (rightFirst _ List.mem_cons_self leftStops).elim
  | @step tick start finish r i tail data live fetched form observed grants rest ih =>
    cases right with
    | nil => exact (leftFirst _ List.mem_cons_self rightStops).elim
    | @step _ _ _ q j next otherData _ fetchedOther _ _ _ restOther =>
      let nextCPU := {start with mem := env.memory tick start}
      have code : VerifyCode s.rip nextCPU := by
        intro image off fit
        exact (congrArg UInt8.ofBitVec (env.keeps tick start _ (held _ (entry.code_within image off fit)))).trans
          (known image off fit)
      cases verifier_fetch_unique code fetched fetchedOther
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
      obtain ⟨sameLength, sameEnd⟩ := ih survives restOther leftStops rightStops
        (fun e seen => leftFirst e (List.mem_cons_of_mem _ seen))
        (fun e seen => rightFirst e (List.mem_cons_of_mem _ seen))
      exact ⟨congrArg (· + 1) sameLength, sameEnd⟩

end Discv5.IDVerify.X86_64
