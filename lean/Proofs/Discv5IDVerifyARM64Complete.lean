import Proofs.Discv5IDVerifyARM64Verify
import Proofs.Discv5IDVerifyARM64VerifyAccess

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region EnvironmentAccess DataRace borrow_accesses_race_free)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned stackRegion_valid regionSlice regionSlice_inside
  regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word decodedEvents)
open Crypto.P256.ModPow.ARM64 (mask_aligned SystemFrame)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 12000
attribute [local irreducible] runDecoded reference verifyChild

def publishValue (before : BitVec 64) : Secp256k1Verify.Result → BitVec 64
  | .invalidKey => before
  | .checked value => if value then 1 else 0

def published (s : State) : BitVec 64 :=
  publishValue (s.mem.read64 (output s).base) (reference (inputs s))

structure Verified (layout : LinkLayout) (initial out : State) : Prop where
  continuation : out.pc = initial.pc + 0x94#64
  stack : out.sp = initial.sp - 288#64
  live : out.status = .Running
  result : out.readReg64 .x0 = BitVec.ofNat 64 (reference (inputs initial)).status
  word : out.mem.read64 (output initial).base = published initial
  savedCells : ∀ p, (saved initial).Contains p → out.mem.cells p = (frameMem initial 96).cells p
  exterior : ∀ p, ¬ (Discv5.IDVerify.ARM64.stack initial).Contains p →
    (reference (inputs initial) = .invalidKey ∨ ¬ (output initial).Contains p) →
    out.mem.cells p = initial.mem.cells p
  code : (image layout initial.pc).CodeLoaded out.mem
  platform : SystemFrame initial out

structure VerifyExecution (layout : LinkLayout) (initial after child out : State)
    (trace : List InstructionObservation) : Prop where
  registers : VerifyRegisters initial child layout
  key : octets child.mem (child.readReg64 .x0) 33 = (inputs initial).publicKey.toList
  digest : memoryBytes32 child.mem (child.readReg64 .x1) = (inputs initial).digest.map UInt8.toBitVec
  signature : octets child.mem (child.readReg64 .x2) 64 = (inputs initial).signature.data.toList
  entry : Verifier.Entry child
  curve : Verifier.CurveConstants child
  run : Crypto.ARM64.Linked.LinkedExecution (Verifier.images child.pc) child trace out
  returnSite : out.pc = child.readReg64 .lr
  path : FetchedTrace (program initial.pc layout) after
    (decodedEvents verifyCode after ++ [instructionObservation (Call.verify.instruction layout) (verifySetup after)] ++
      trace) out

set_option maxHeartbeats 10000000 in
theorem runVerify {layout : LinkLayout} {initial after : State}
    (entry : CallerEntry layout initial) (linked : VerifyLinked layout initial)
    (h : Hashed initial after) :
    ∃ out, BoundedTrace (program initial.pc layout) after out
      (5 + Secp256k1Verify.ARM64.instructionBound) (callScope layout initial) ∧ Verified layout initial out ∧
        ∃ trace, VerifyExecution layout initial after (verifyChild layout initial after) out trace := by
  let child := verifyChild layout initial after
  obtain ⟨setup, regs, memory, physical⟩ := prepareVerify entry h
  have key : octets child.mem (child.readReg64 .x0) 33 = (inputs initial).publicKey.toList := by
    rw [regs.key, memory]
    change octets after.mem (callerKey initial).base 33 = (readVector initial.mem (callerKey initial).base 33).toList
    rw [readVector_octets]
    apply octets_congr
    intro i hi
    exact h.outside _ (fun hp => entry.keySeparate _ ⟨hp,
      caller_region_contains_offset _ entry.keyGrant.valid i hi⟩)
  have digest : memoryBytes32 child.mem (child.readReg64 .x1) = (inputs initial).digest.map UInt8.toBitVec := by
    rw [regs.digest, memory]
    exact h.digest
  have signature : octets child.mem (child.readReg64 .x2) 64 = (inputs initial).signature.data.toList := by
    rw [regs.signature, memory, inputs_signature]
    change octets after.mem (initial.readReg64 .x2 + 96#64) 64 =
      octets initial.mem (initial.readReg64 .x2 + 96#64) 64
    apply octets_congr
    intro i hi
    apply h.outside
    intro hp
    apply entry.headerSeparate _ ⟨hp, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (callerHeader initial) entry.headerGrant.valid (96 + i)
      (by change 96 + i < 1064; omega)
  obtain ⟨admitted, curve⟩ := admitVerify entry linked h regs memory
  obtain ⟨events, out, serial, finished, estimated⟩ := verify_serial
    (inputs initial) admitted curve key digest signature
  have dst : Secp256k1Verify.ARM64.output child = output initial := by
    unfold Secp256k1Verify.ARM64.output
    rw [regs.output]
    rfl
  have low := verifyStackWindow regs
  have baseValid := entry.stackGrant.toReadable.valid
  have lowerInside := regionSlice_inside (stack initial) 0 1856 baseValid
    (by change 0 + 1856 ≤ 2144; decide)
  have outside p (hp : ¬ (stack initial).Contains p)
      (outputSafe : reference (inputs initial) = .invalidKey ∨ ¬ (output initial).Contains p) :
      out.mem.cells p = initial.mem.cells p := by
    apply (finished.frame p (fun atLow => hp (lowerInside p (low ▸ atLow))) _).trans
    · rw [memory]
      exact h.outside p hp
    · change _ ∨ ¬ (Secp256k1Verify.ARM64.output child).Contains p
      rwa [dst]
  have saves p (hp : (saved initial).Contains p) : out.mem.cells p = (frameMem initial 96).cells p := by
    apply (finished.frame p _ _).trans
    · rw [memory]
      exact h.savedCells p hp
    · intro atLow
      have apart := regionSlices_disjoint (stack initial) 0 1856 2048 96 baseValid
        (by decide) (by change 2048 + 96 ≤ 2144; decide)
      exact apart p ⟨low ▸ atLow, savedWindow initial ▸ hp⟩
    · right
      rw [dst]
      exact fun atOutput => entry.outputSeparate p ⟨saved_inside entry p hp, atOutput⟩
  have before : after.mem.read64 (output initial).base = initial.mem.read64 (output initial).base := by
    apply read64_eq_of_cells
    intro i
    apply h.outside
    intro hp
    exact entry.outputSeparate _ ⟨hp,
      caller_region_contains_offset _ entry.outputGrant.toReadable.valid i.val i.isLt⟩
  have sameBefore : child.mem.read64 (child.readReg64 .x3) = initial.mem.read64 (output initial).base := by
    rw [memory, regs.output, before]
  have transport (value : Secp256k1Verify.Result) (returned : Secp256k1Verify.ARM64.Returned child out value) :
      out.mem.read64 (output initial).base =
        publishValue (initial.mem.read64 (output initial).base) value := by
    have dstRead : out.mem.read64 (output initial).base = out.mem.read64 (child.readReg64 .x3) :=
      congrArg out.mem.read64 regs.output.symm
    cases value
    · exact dstRead.trans (returned.resultWord.trans sameBefore)
    · exact dstRead.trans returned.resultWord
  have publishWord : out.mem.read64 (output initial).base = published initial :=
    transport (reference (inputs initial)) finished
  have code : (image layout initial.pc).CodeLoaded out.mem := by
    apply Discv5.Hash.ARM64.native_image_preserved entry.wrapper
    intro i hi
    obtain ⟨_, valid, _⟩ := codeLoaded_iff.mp entry.wrapper
    have sz : (image layout initial.pc).code.length = 188 := by cases layout <;> rfl
    rw [sz] at valid hi
    have p := caller_region_contains_offset (wrapperCode initial) valid i hi
    exact outside _ (fun hp => entry.codeSeparate _ ⟨hp, p⟩)
      (.inr (fun atOutput => linked.outputWrapper _ ⟨atOutput, p⟩))
  have sourceEq : Secp256k1Verify.ARM64.input child = callerKey initial := by
    unfold Secp256k1Verify.ARM64.input
    rw [regs.key]
    rfl
  have digestEq : Secp256k1Verify.ARM64.hash child = digestBuffer initial := by
    unfold Secp256k1Verify.ARM64.hash
    rw [regs.digest]
    rfl
  have sigEq : Secp256k1Verify.ARM64.signature child = callerSignature initial := by
    unfold Secp256k1Verify.ARM64.signature
    rw [regs.signature]
    rfl
  have imageEq : Verifier.linked child = verifyImage layout initial := by
    unfold Secp256k1Verify.ARM64.linked
    rw [regs.pc]
    rfl
  have owns p (hit : (Secp256k1Verify.ARM64.scope child).exclusive p) :
      (callScope layout initial).exclusive p := by
    rcases hit with scratch | result
    · exact .inl (lowerInside p (low ▸ scratch))
    · exact .inr (dst ▸ result)
  have holds p (hit : (Secp256k1Verify.ARM64.scope child).protected p) :
      (callScope layout initial).protected p := by
    rcases hit with (keyRead | digestRead | signatureRead | imageRead) | writes
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (sourceEq ▸ keyRead)))))))))
    · exact .inr (.inl (regionSlice_inside _ 2016 32 baseValid (by change 2016 + 32 ≤ 2144; decide)
        p (digestWindow initial ▸ (digestEq ▸ digestRead))))
    · have sig : (callerSignature initial).Contains p := sigEq ▸ signatureRead
      have inside := regionSlice_inside (callerHeader initial) 96 64 entry.headerGrant.valid
        (by change 96 + 64 ≤ 1064; decide) p sig
      apply Or.inl
      iterate 9 apply Or.inr
      exact .inl inside
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (imageEq ▸ imageRead)))))))
    · exact .inr (owns p writes)
  obtain ⟨safe, verifyPlatform⟩ := verifier_access admitted curve serial finished.continuation
  have ran : BoundedTrace (program initial.pc layout) child out Secp256k1Verify.ARM64.instructionBound
      (callScope layout initial) := by
    refine ⟨events, linked_trace serial, estimated, ?_⟩
    intro e found
    have grant := safe e found
    exact ⟨fun p hp => holds p (grant.1 p hp), fun p hp => owns p (grant.2.1 p hp),
      grant.2.2.1, grant.2.2.2⟩
  have prepPlatform : SystemFrame after child := by
    change SystemFrame after (verifyChild layout initial after)
    unfold verifyChild
    exact (verify_setup_platform after).trans (call_platform layout initial.pc .verify (verifySetup after))
  exact ⟨out, setup.append ran, ⟨finished.continuation.trans regs.link,
    finished.stackRestored.trans regs.sp, finished.live, finished.status, publishWord, saves,
    outside, code, (h.platform.trans prepPlatform).trans verifyPlatform⟩,
    events, regs, key, digest, signature, admitted, curve, serial, finished.continuation,
    physical.append (linked_trace serial)⟩

structure Completed (initial out : State) : Prop where
  continuation : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = BitVec.ofNat 64 (Discv5.IDVerify.status (reference (inputs initial)))
  word : out.mem.read64 (output initial).base = published initial
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)
  platform : SystemFrame initial out
  exterior : ∀ p, ¬ (Discv5.IDVerify.ARM64.stack initial).Contains p →
    (reference (inputs initial) = .invalidKey ∨ ¬ (output initial).Contains p) →
    out.mem.cells p = initial.mem.cells p

structure ExitExecution (layout : LinkLayout) (initial before out : State) : Prop where
  access : ExitAccess (translateStatus before)
  savedLink : (translateStatus before).mem.read64 ((translateStatus before).sp + 192#64 + 8#64) =
    initial.readReg64 .lr
  path : FetchedTrace (program initial.pc layout) before
    (statusEvents before ++ decodedEvents leave (translateStatus before)) out

set_option maxHeartbeats 2500000 in
theorem finish {layout : LinkLayout} {initial out : State} (entry : CallerEntry layout initial)
    (v : Verified layout initial out) :
    ∃ returned, BoundedTrace (program initial.pc layout) out returned 10 (callScope layout initial) ∧ Completed initial returned ∧
      ExitExecution layout initial out returned := by
  let u := translateStatus out
  have translation := translate_effect out
  have statusRun := status_bound v.continuation v.code v.live
    (scope := callScope layout initial) (entry.wrapperFetch 0x94 (by decide))
    (entry.wrapperFetch 0x98 (by decide))
  have pc : u.pc = initial.pc + 0x9c#64 := by
    change (translateStatus out).pc = _
    rw [translation.pc, v.continuation, BitVec.add_assoc]
    rfl
  have addr : u.sp + 192#64 = (saved initial).base := by
    change (translateStatus out).sp + 192#64 = initial.sp - 96#64
    rw [translation.stack, v.stack]
    have same (p : BitVec 64) : p - 288#64 + 192#64 = p - 96#64 := by bv_decide
    exact same initial.sp
  have enough : 96 ≤ initial.sp.toNat := Nat.le_trans (by decide) entry.stackSize
  have valid : (saved initial).Valid := stackRegion_valid _ _ enough
  have belongs (i : Fin 12) (j : Nat) (hj : j < 8) :
      (saved initial).Contains (u.sp + 192#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) := by
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j < 96; have := i.isLt; omega)
  have agrees (i : Fin 12) : CellsOnRange u.mem (frameMem initial 96)
      (u.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 :=
    fun j hj => by
      change (translateStatus out).mem.cells _ = _
      rw [translation.memory]
      exact v.savedCells _ (belongs i j hj)
  have accessGrant : ExitAccess u := by
    refine ⟨?_, ?_⟩
    · rw [addr]
      exact mask_aligned _ (stackRegion_aligned initial.sp 96 entry.alignment (by decide) enough)
    · intro i
      rw [canRead_cells_eq _ _ _ _ (agrees i), addr]
      unfold frameMem
      apply Crypto.HMACSHA256.ARM64.writeWords_canRead
      exact caller_region_read initial.mem (saved initial) valid
        (fun p hp => entry.stackGrant.bytes p (saved_inside entry p hp)) _ _
        (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  let result := runDecoded leave u
  have release : Exited u result := exit_effect u accessGrant
  have alive : result.status = .Running := release.live.trans (translation.running.trans v.live)
  have loaded : (image layout initial.pc).CodeLoaded u.mem := translation.memory.symm ▸ v.code
  have tail := fragment_bound (body_decoded layout).2.2.2.2.2.2 pc loaded alive
    (scope := callScope layout initial) (fun _ h => .inl (.inl h))
    (fun e found item access j byte => .inl (saved_inside entry _
      (exit_data accessGrant (saved initial) valid rfl addr.symm e found item access j byte)))
  have words (i : Fin 12) : u.mem.read64 (u.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val) := by
    have cells := read64_eq_of_cells (m := u.mem) (n := frameMem initial 96)
      (base := u.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) (fun j => agrees i j.val j.isLt)
    rw [cells, addr]
    unfold frameMem
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have returnLink : result.pc = initial.readReg64 .lr := by
    have link := words ⟨1, by decide⟩
    change u.mem.read64 (u.sp + 192#64 + 8#64) = initial.readReg64 .lr at link
    rw [BitVec.add_assoc] at link
    exact release.pc.trans link
  have restore : result.sp = initial.sp := by
    rw [release.stack, translation.stack, v.stack]
    exact BitVec.sub_add_cancel initial.sp 288#64
  have tailPhysical := fragment_trace (body_decoded layout).2.2.2.2.2.2 pc loaded alive
  have branchPhysical := status_physical v.continuation v.code v.live
  have savedLink := words ⟨1, by decide⟩
  exact ⟨result, statusRun.append tail, ⟨returnLink, restore, alive,
    release.status.trans (translate_reference (inputs initial) out v.result),
    (congrArg (fun m : Memory => m.read64 (output initial).base)
      (release.memory.trans translation.memory)).trans v.word,
    fun i => (release.saved i).trans (words i),
    (v.platform.trans (status_platform out)).trans (wrapper_platform u leave (by decide +kernel)),
    fun p hp safe => (congrArg (fun m : Memory => m.cells p)
      (release.memory.trans translation.memory)).trans (v.exterior p hp safe)⟩,
    accessGrant, savedLink, branchPhysical.append tailPhysical⟩

theorem CallerEntry.completeBounded {layout : LinkLayout} {initial : State} (entry : CallerEntry layout initial)
    (digest : DigestLinked layout initial) (verifier : VerifyLinked layout initial) :
    ∃ out, BoundedTrace (program initial.pc layout) initial out
      (818 + 5 + hashInstructionBound + (5 + Secp256k1Verify.ARM64.instructionBound) + 10)
      (callScope layout initial) ∧
      Completed initial out := by
  obtain ⟨hashed, first, h⟩ := entry.hashPayload digest
  obtain ⟨verified, middle, v, _⟩ := runVerify entry verifier h
  obtain ⟨returned, last, result, _⟩ := finish entry v
  exact ⟨returned, (first.append middle).append last, result⟩

theorem CallerEntry.completeAccesses {layout : LinkLayout} {initial : State} (entry : CallerEntry layout initial)
    (digest : DigestLinked layout initial) (verifier : VerifyLinked layout initial) :
    ∃ out events, FetchedTrace (program initial.pc layout) initial events out ∧ Completed initial out ∧
      ∀ e ∈ events, ∀ peer, EnvironmentAccess (callScope layout initial) peer →
        ¬DataRace (observedAccessEvent e) peer := by
  obtain ⟨out, ⟨events, fetched, _, grants⟩, completed⟩ := entry.completeBounded digest verifier
  exact ⟨out, events, fetched, completed, fun e hit peer permitted =>
    borrow_accesses_race_free _ _ _ (grants e hit) permitted⟩

theorem CallerEntry.complete {layout : LinkLayout} {initial : State} (entry : CallerEntry layout initial)
    (digest : DigestLinked layout initial) (verifier : VerifyLinked layout initial) :
    ∃ out, Steps (program initial.pc layout) initial out ∧ Completed initial out := by
  obtain ⟨out, bounded, result⟩ := entry.completeBounded digest verifier
  exact ⟨out, bounded.steps, result⟩

theorem CallerEntry.completeFirst {layout : LinkLayout} {initial : State}
    (entry : CallerEntry layout initial) (digest : DigestLinked layout initial)
    (verifier : VerifyLinked layout initial)
    (continuation : ¬ (callScope layout initial).protected (initial.readReg64 .lr)) :
    ∃ out, StepsUntil (program initial.pc layout) (fun s => s.pc = initial.readReg64 .lr) initial out ∧
      Completed initial out ∧
      ∀ other, StepsUntil (program initial.pc layout) (fun s => s.pc = initial.readReg64 .lr) initial other →
        other.pc = initial.readReg64 .lr → other = out := by
  obtain ⟨out, ⟨events, fetched, _, permits⟩, value⟩ := entry.completeBounded digest verifier
  have run := fetched.beforeReturn (initial.readReg64 .lr) (fun event member hit =>
    continuation (hit ▸ (permits event member).1 _ (.inl ⟨0, by decide, by simp⟩)))
  exact ⟨out, run, value, fun other trace final => firstReturn_unique trace final run value.continuation⟩

end Discv5.IDVerify.ARM64
