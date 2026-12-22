import Proofs.Discv5IDVerifyX86PublicCopies
import Proofs.Discv5IDVerifyX86PublicDigest

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Discv5.Hash.X86_64 (allEvents instructionBound Runs scope)

structure LoadedInvocation (base sha keccak : Val) (layout : LinkLayout) (shaWord keccakWord : UInt32)
    (outer : BorrowScope) (initial : Cpu) where
  caller : Authority
  hashAuthority : Authority
  verifyAuthority : Authority
  copies : CopiesLoader outer base layout caller initial
  hashCaller : HashCaller outer base layout caller sha keccak initial
  hashLoader : DigestLoader outer hashAuthority (hashAddress layout base) sha keccak
      (base + 0x82#64) shaWord keccakWord initial
  verifyCaller : VerifierCaller outer base layout caller initial
  verifyLoader : VerifierPlacement outer verifyAuthority base layout initial
  resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial verifyAuthority initial.mem
  result : ResultPlacement initial

private theorem digest_report {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {before hashed : Cpu}
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority outer caller) (live : before.ms = none)
    {mem : Mem} {events : List Event}
    (held : let child := Edge.digest.enter layout base (execute digestSetup before)
      ∀ p, (scope child 155 (hashAddress layout base) sha keccak).protected p → outer.protected p)
    (owned : let child := Edge.digest.enter layout base (execute digestSetup before)
      ∀ p, (scope child 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p)
    (setup : let child := Edge.digest.enter layout base (execute digestSetup before)
      LinkedSchedule (family base layout) caller env tick before (hashCallerTrace layout before) {child with mem := mem})
    (ran : let child := Edge.digest.enter layout base (execute digestSetup before)
      Runs (hashAddress layout base) sha keccak shaWord keccakWord {child with mem := mem} hashed 155
        (narrowEnvironment env held owned) (tick + (hashCallerTrace layout before).length) events)
    (link : mem.readSize .q ((Edge.digest.enter layout base (execute digestSetup before)).regs.get .rsp) = base + 0x82#64)
    (cost : let child := Edge.digest.enter layout base (execute digestSetup before)
      (allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events).length ≤ instructionBound child)
    (access : let child := Edge.digest.enter layout base (execute digestSetup before)
      ∀ e ∈ allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events,
        Discv5.Hash.X86_64.AllowedEvent outer e) :
    let child := Edge.digest.enter layout base (execute digestSetup before)
    let body := allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events
    let next := tick + (hashCallerTrace layout before).length + body.length
    HashObserves env base layout caller sha keccak shaWord keccakWord tick next before hashed
      (linkedTrace (hashCallerTrace layout before ++ body)) := by
  refine ⟨mem, events, held, owned, setup, ran, link, rfl, ?_, ?_, ?_, access, ?_⟩
  · simp [linkedTrace, Nat.add_assoc]
  · simpa only [linkedTrace, List.length_append, List.length_map, Nat.add_le_add_iff_left] using cost
  · exact (digest_setup_effect before live).selector
  · apply linked_trace_access
    intro e member
    exact (List.mem_append.mp member).elim (linked_schedule_access setup rights e) (access e)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 30000 in
theorem LoadedInvocation.public_reports {base sha keccak : Val} {layout : LinkLayout} {shaWord keccakWord : UInt32}
    {oa ob : BorrowScope} {a b : Cpu} (left : LoadedInvocation base sha keccak layout shaWord keccakWord oa a)
    (right : LoadedInvocation base sha keccak layout shaWord keccakWord ob b)
    (ea : Environment oa) (eb : Environment ob) (tickA tickB : Nat) (same : PublicInput a b) :
    ∃ finalA finalB trace,
      ObservedInvocation ea base layout left.caller left.verifyAuthority sha keccak shaWord keccakWord tickA a finalA trace ∧
      ObservedInvocation eb base layout right.caller right.verifyAuthority sha keccak shaWord keccakWord tickB b finalB trace := by
  obtain ⟨tdA, tcA, teA, tfA, dA, cA, eA, rA, hA, finalA, d, c, e, r, hashA,
    ⟨memA, _, heldA, ownedA, setupA, digestA, linkA, costA, accessA, verifyA⟩, doneA⟩ :=
      run_from_loader (env := ea) (tick := tickA) left.copies left.hashCaller left.hashLoader
        left.verifyCaller left.verifyLoader left.resident left.result
  obtain ⟨tdB, tcB, teB, tfB, dB, cB, eB, rB, hB, finalB, d', c', e', r', hashB,
    ⟨memB, _, heldB, ownedB, setupB, digestB, linkB, costB, accessB, verifyB⟩, doneB⟩ :=
      run_from_loader (env := eb) (tick := tickB) right.copies right.hashCaller right.hashLoader
        right.verifyCaller right.verifyLoader right.resident right.result
  have la := left.copies.live
  have lb := right.copies.live
  have ra := left.copies.rights
  have rb := right.copies.rights
  let firstA : CopyPrefix ea base layout left.caller tickA a .domain tickA a := .start
  let firstB : CopyPrefix eb base layout right.caller tickB b .domain tickB b := .start
  have secondA := CopyPrefix.challenge (start := tickA) d
  have secondB := CopyPrefix.challenge (start := tickB) d'
  have thirdA := secondA.ephemeral c
  have thirdB := secondB.ephemeral c'
  have fourthA := thirdA.destination e
  have fourthB := thirdB.destination e'
  obtain ⟨dt, ds, ds'⟩ := firstA.paired_next firstB d d' ra rb la lb same.pc same
  obtain ⟨ct, cs, cs'⟩ := secondA.paired_next secondB c c' ra rb la lb (d.result.pc.trans d'.result.pc.symm) same
  obtain ⟨et, es, es'⟩ := thirdA.paired_next thirdB e e' ra rb la lb (c.result.pc.trans c'.result.pc.symm) same
  obtain ⟨rt, rs, rs'⟩ := fourthA.paired_next fourthB r r' ra rb la lb (e.result.pc.trans e'.result.pc.symm) same
  have digestBoundaryA := digest_boundary_after_copies fourthA r la
  have digestBoundaryB := digest_boundary_after_copies fourthB r' lb
  obtain ⟨digestSetup, digestArgs⟩ := digestBoundaryA.public_arguments digestBoundaryB same
    (r.result.pc.trans r'.result.pc.symm) r.result.live r'.result.live
  have hashReportA := digest_report ra r.result.live heldA ownedA setupA digestA linkA costA accessA
  have hashReportB := digest_report rb r'.result.live heldB ownedB setupB digestB linkB costB accessB
  have sameHash := hashReportA.same_trace hashReportB digestSetup digestArgs
  have seqA : CopySequence base a dA cA eA rA := ⟨d.result, c.result, e.result, r.result⟩
  have seqB : CopySequence base b dB cB eB rB := ⟨d'.result, c'.result, e'.result, r'.result⟩
  have verifyBoundaryA := verifier_boundary_after_hash seqA la hashA.abi hashA.live
  have verifyBoundaryB := verifier_boundary_after_hash seqB lb hashB.abi hashB.live
  have commonVerifier := same.verifier verifyBoundaryA verifyBoundaryB verifyA.input verifyB.input
  obtain ⟨events, returnedA, returnedB, resultA, resultB, reportA, reportB⟩ := verifyA.paired verifyB commonVerifier
  have sameSetup := verifyBoundaryA.setup_public verifyBoundaryB same (hashA.pc.trans hashB.pc.symm) hashA.live hashB.live
  have sameTail := verifyBoundaryA.tail_public verifyBoundaryB same verifyA.input verifyB.input
    resultA resultB left.verifyCaller.tail
  have sameVerify : linkedTrace (verifierSetupTrace layout hA ++ events ++ returnTrace returnedA) =
      linkedTrace (verifierSetupTrace layout hB ++ events ++ returnTrace returnedB) := by
    rw [sameSetup, sameTail]
  have outA := observed_from_reports la d c e ds cs es rs hashReportA reportA doneA
  have outB := observed_from_reports lb d' c' e' ds' cs' es' rs' hashReportB reportB doneB
  rw [← sameHash, ← sameVerify] at outB
  exact ⟨finalA, finalB, _, outA, outB⟩

end Discv5.IDVerify.X86_64
