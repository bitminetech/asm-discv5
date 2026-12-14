import Proofs.Discv5IDVerifyX86ThroughHash
import Proofs.Discv5IDVerifyX86TailRun

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants DataPermitted)
open Crypto.X86_64 (DataByte Environment Event savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Hash.X86_64 (allEvents Runs writableStack digestOutput instructionBound)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64
  (Entry CurveConstants FieldConstants fullFamily NativeResult scope acceptedBound)

theorem linked_schedule_access {Image : Type} {family : Crypto.X86_64.Linked.Family Image}
    {a : Authority} {outer : BorrowScope} {env : Environment outer} {tick : Nat}
    {s t : Cpu} {events : List Event}
    (run : LinkedSchedule family a env tick s events t)
    (rights : ScopedAuthority outer a) :
    ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact authorized_event rights (fun p hit => (allowed.1 p hit).2)
        (fun a present p hit => (allowed.2 a present p hit).2)
    · exact ih e later

private theorem scoped_verifier_authority {outer inner : BorrowScope} {a : Authority}
    (rights : ScopedAuthority inner a) (held : ∀ p, inner.protected p → outer.protected p)
    (owned : ∀ p, inner.exclusive p → outer.exclusive p) : ScopedAuthority outer a :=
  ⟨fun p h => held p (rights.1 p h), fun p h => owned p (rights.2 p h),
    fun p h => held p (rights.3 p h)⟩

def returnTrace (s : Cpu) : List Event :=
  statusTrace s ++ parentTrace leave (statusRoute s)

structure VerifyStage {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (caller callee : Authority) (tick : Nat) (initial hashed final : Cpu) : Prop where
  run : let ready := execute verifySetup hashed
    let child := verifierCall layout base ready
    let prep := parentTrace verifySetup hashed
    let call := [(ready.rip, Edge.verify.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
    ∃ prepared entered : Mem, ∃ returned events,
      LinkedSchedule (family base layout) caller env tick hashed prep {ready with mem := prepared} ∧
      LinkedSchedule (family base layout) caller env (tick + prep.length) {ready with mem := prepared} call
        {child with mem := entered} ∧
      KeepsBorrowed outer child.mem.read entered.read ∧
      LinkedSchedule (fullFamily child.rip) callee env (tick + prep.length + 1) {child with mem := entered} events returned ∧
      NativeResult child returned ∧ events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ base + 0x99#64) ∧
      LinkedSchedule (family base layout) caller env (tick + prep.length + 1 + events.length)
        returned (returnTrace returned) final ∧
      (∀ e ∈ prep ++ call ++ events ++ returnTrace returned, Discv5.Hash.X86_64.AllowedEvent outer e)
  context : let child := verifierCall layout base (execute verifySetup hashed)
    Entry child callee ∧ ScopedAuthority (scope child) callee ∧ CurveConstants child ∧ FieldConstants child ∧
      child.rip.toNat % 8 = 0 ∧
      (∀ p, (scope child).protected p → outer.protected p) ∧ (∀ p, (scope child).exclusive p → outer.exclusive p)
  input : let child := verifierCall layout base (execute verifySetup hashed)
    Discv5.Imported.Secp256k1Verify.X86_64.nativeInput child =
      Discv5.Imported.Secp256k1Verify.inputOfBytes (inputs initial).publicKey.toList (inputs initial).digest.toList
        (inputs initial).signature.data.toList
  pc : final.rip = returnPC initial
  sp : final.regs.get .rsp = initial.regs.get .rsp + 8#64
  saves : ∀ i : Fin 6, final.regs.get (savedReg i) = initial.regs.get (savedReg i)
  live : final.ms = none
  status : final.regs.get .rax = BitVec.ofNat 64 (status (reference (inputs initial)))
  answer : let child := verifierCall layout base (execute verifySetup hashed)
    match reference (inputs initial) with
    | .invalidKey => ∀ p, (Discv5.Imported.Secp256k1Verify.X86_64.output child).Contains p → final.mem.read p = child.mem.read p
    | .checked valid => final.mem.readSize .q (initial.regs.get .r8) = if valid then 1#64 else 0#64
  frame : let child := verifierCall layout base (execute verifySetup hashed)
    ∀ p, outer.protected p → ¬(Discv5.Imported.Secp256k1Verify.X86_64.stack child).Contains p → ¬(Discv5.Imported.Secp256k1Verify.X86_64.output child).Contains p →
      (∀ i < 8, p ≠ hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) → final.mem.read p = hashed.mem.read p

set_option maxRecDepth 28000 in
set_option maxHeartbeats 6000000 in
theorem verifier_after_hash_run {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {caller verifierAuthority : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {initial domain challenge ephemeral before hashed : Cpu}
    {t td tc te tf : Nat}
    (live : initial.ms = none)
    (first : CopyStage env base layout caller .domain t td initial domain)
    (second : CopyStage env base layout caller .challenge td tc domain challenge)
    (third : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout caller .destination te tf ephemeral before)
    (hash : HashStage env base layout caller sha keccak shaWord keccakWord tf initial before hashed)
    (code : CodeAuthority (chunks layout) base caller) (rights : ScopedAuthority outer caller)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (visible : ∀ a, verifierAddress initial a → outer.protected a)
    (offSaved : ∀ a, verifierAddress initial a → 48 ≤ (a - savedBase initial).toNat)
    (offPayload : ∀ a, verifierAddress initial a →
      ∀ i < 155, a ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ a, verifierAddress initial a →
      ∀ i < 8, a ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i)
    (offHash : ∀ a, verifierAddress initial a →
      let child := Edge.digest.enter layout base (execute digestSetup before)
      ¬(writableStack child).Contains a ∧ ¬(digestOutput child).Contains a)
    (saved : ∀ i < 56, outer.protected (savedBase initial + BitVec.ofNat 64 i))
    (hashSavesApart : ∀ i < 56,
      let p := savedBase initial + BitVec.ofNat 64 i
      let child := Edge.digest.enter layout base (execute digestSetup before)
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p)
    (verifySavesApart : ∀ i < 56,
      let p := savedBase initial + BitVec.ofNat 64 i
      let child := verifierCall layout base (execute verifySetup hashed)
      ¬(Discv5.Imported.Secp256k1Verify.X86_64.stack child).Contains p ∧ ¬(Discv5.Imported.Secp256k1Verify.X86_64.output child).Contains p)
    (verifyImageApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let p := base + BitVec.ofNat 64 i
      let child := verifierCall layout base (execute verifySetup hashed)
      ¬(Discv5.Imported.Secp256k1Verify.X86_64.stack child).Contains p ∧ ¬(Discv5.Imported.Secp256k1Verify.X86_64.output child).Contains p ∧
        ∀ j < 8, p ≠ hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (data : DataGrants caller verifySetup hashed)
    (spill : ∀ p, DataByte ⟨true, (execute verifySetup hashed).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ caller.writable p)
    (target : canonical (base + BitVec.ofInt 64 (verifyOffset layout)) = true)
    (entry : Entry (verifierCall layout base (execute verifySetup hashed)) verifierAuthority)
    (calleeRights : ScopedAuthority (scope (verifierCall layout base (execute verifySetup hashed))) verifierAuthority)
    (curve : CurveConstants (verifierCall layout base (execute verifySetup hashed)))
    (field : FieldConstants (verifierCall layout base (execute verifySetup hashed)))
    (align : (verifierCall layout base (execute verifySetup hashed)).rip.toNat % 8 = 0)
    (held : ∀ p, (scope (verifierCall layout base (execute verifySetup hashed))).protected p → outer.protected p)
    (owned : ∀ p, (scope (verifierCall layout base (execute verifySetup hashed))).exclusive p → outer.exclusive p)
    (outputFit : (Discv5.Imported.Secp256k1Verify.X86_64.output (verifierCall layout base (execute verifySetup hashed))).Valid)
    (outputHeld : ∀ p, (Discv5.Imported.Secp256k1Verify.X86_64.output (verifierCall layout base (execute verifySetup hashed))).Contains p → outer.protected p)
    (tailTarget : canonical (base + 0xa3#64) = true) (returnTarget : canonical (returnPC initial) = true)
    (savedRead : ∀ j, j + 8 ≤ 56 →
      DataPermitted caller ⟨false, savedBase initial + BitVec.ofNat 64 j, 8⟩) :
    ∃ mem events final,
      let callee := Edge.digest.enter layout base (execute digestSetup before)
      let hashEvents := allEvents (hashAddress layout base) sha keccak {callee with mem := mem} 155 events
      let tick := tf + (hashCallerTrace layout before).length + hashEvents.length
      ∃ held : ∀ p, (Discv5.Hash.X86_64.scope callee 155 (hashAddress layout base) sha keccak).protected p → outer.protected p,
      ∃ owned : ∀ p, (Discv5.Hash.X86_64.scope callee 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p,
        LinkedSchedule (family base layout) caller env tf before (hashCallerTrace layout before) {callee with mem := mem} ∧
        Runs (hashAddress layout base) sha keccak shaWord keccakWord {callee with mem := mem} hashed 155
          (narrowEnvironment env held owned) (tf + (hashCallerTrace layout before).length) events ∧
        mem.readSize .q (callee.regs.get .rsp) = base + 0x82#64 ∧
        hashEvents.length ≤ instructionBound callee ∧
        (∀ e ∈ hashEvents, Discv5.Hash.X86_64.AllowedEvent outer e) ∧
        VerifyStage env base layout caller verifierAuthority tick initial hashed final := by
  let prep := parentTrace verifySetup hashed
  let hashChild := Edge.digest.enter layout base (execute digestSetup before)
  obtain ⟨hashMem, hashEvents, hashHeld, hashOwned, hashSetup, hashRun, hashLink, hashBound, hashAccess⟩ := hash.run
  let tick := tf + (hashCallerTrace layout before).length +
    (allEvents (hashAddress layout base) sha keccak {hashChild with mem := hashMem} 155 hashEvents).length
  have copies : CopySequence base initial domain challenge ephemeral before :=
    ⟨first.result, second.result, third.result, fourth.result⟩
  have frames := copy_window_frames live first second third fourth
  have digestApart (i : Nat) (within : i < 32) (j : Nat) (inside : j < 8) :
      hashed.regs.get .rsp + 160#64 + BitVec.ofNat 64 i ≠ hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    bv_omega
  obtain ⟨rawInput, outputPointer⟩ := verifier_after_hash copies frames live hash.live hash.abi hash.digest
    visible offSaved offPayload offLink offHash hash.frame digestApart
  obtain ⟨prepared, entered, returned, events, args, call, enteredAgreement, run, result, pc, sp, bound, firstReturn, frame⟩ :=
    verifier_from_parent hash.pc hash.live hash.image code rights imageHeld data spill target entry calleeRights curve field
      align held owned env tick hashed.mem (KeepsBorrowed.refl _ _)
  have returnImage := wrapper_image_after_verifier (out := returned) hash.image imageHeld verifyImageApart frame
  have tailPC : canonical (returned.rip + 10#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact tailTarget
  have callerSP := (hash_return_registers fourth.result.live hash.abi).1.trans
    (copies.arguments live).2.2.2.2.2.2.2.2.2.1
  obtain ⟨link, originalSaves⟩ := saved_through_hash_verifier copies frames live hash.abi
    saved hash.frame hashSavesApart frame verifySavesApart
  obtain ⟨branchData, fallbackData, leaveData⟩ :=
    tail_grants_from_entry result.live tailPC (sp.trans callerSP) savedRead
  obtain ⟨mem, tail, finalPC, finalSP, finalSaves, finalStatus, finalLive, kept⟩ :=
    scheduled_tail pc result.live tailPC returnTarget returnImage code rights imageHeld branchData fallbackData leaveData
      (sp.trans callerSP) link originalSaves env (tick + prep.length + 1 + events.length) returned.mem
      (KeepsBorrowed.refl _ _)
  have linked := (congrArg Discv5.Imported.Secp256k1Verify.reference rawInput).trans (linked_reference (inputs initial))
  obtain ⟨status, answer⟩ := scheduled_tail_reference linked result tailPC outputFit outputHeld kept
  have safe : ∀ e ∈ prep ++ [( (execute verifySetup hashed).rip, Edge.verify.branch layout,
        [⟨true, (execute verifySetup hashed).regs.get .rsp - 8#64, 8⟩])] ++ events ++ returnTrace returned,
        Discv5.Hash.X86_64.AllowedEvent outer e := by
    intro e member
    simp only [List.mem_append] at member
    rcases member with ((h | h) | h) | h
    · exact linked_schedule_access args rights e h
    · exact linked_schedule_access call rights e h
    · exact linked_schedule_access run (scoped_verifier_authority calleeRights held owned) e h
    · exact linked_schedule_access tail rights e h
  let final := {execute leave (statusRoute returned) with mem := mem}
  refine ⟨hashMem, hashEvents, final, hashHeld, hashOwned, hashSetup, hashRun, hashLink, hashBound, hashAccess,
    ⟨⟨prepared, entered, returned, events, args, call, enteredAgreement, run, result, bound, firstReturn, tail, safe⟩,
      ⟨entry, calleeRights, curve, field, align, held, owned⟩, rawInput, finalPC, finalSP, finalSaves, finalLive, finalStatus.trans status, ?_, ?_⟩⟩
  · cases h : Discv5.IDVerify.reference (inputs initial) with
    | invalidKey =>
      rw [h] at answer
      exact answer
    | checked ok =>
      rw [h] at answer
      simpa only [outputPointer] using answer
  · exact fun p held offStack offOutput offLink =>
      (kept p held).trans (frame p held offStack offOutput offLink)

end Discv5.IDVerify.X86_64
