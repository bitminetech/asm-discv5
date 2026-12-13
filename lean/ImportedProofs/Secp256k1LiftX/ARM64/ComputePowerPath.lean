import ImportedProofs.Secp256k1LiftX.ARM64.RhsPath
import ImportedProofs.Secp256k1LiftX.ARM64.PowerAdmission
import ImportedProofs.Secp256k1LiftX.ARM64.EntryResources
import Proofs.P256ModPow.ARMExecution

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end stackRegion_aligned regionSlice_inside regionSlices_disjoint)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.ARM64 (Invocation stack destination leftInput constants publicInput
  originalBase modulusValue inverseWord exponentInput)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Discv5.MessageDecrypt.ARM64 (idle)

private theorem alignedOffset (a : Word) (offset alignment : Nat)
    (boundary : alignment ∣ 2 ^ 64)
    (aAligned : a.toNat % alignment = 0) (offAligned : offset % alignment = 0) :
    (a + BitVec.ofNat 64 offset).toNat % alignment = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ boundary,
    Nat.add_mod, Nat.mod_mod_of_dvd _ boundary, aAligned, offAligned]
  exact Nat.zero_mod _

private theorem call_alignment {initial before : State} (size : 448 ≤ initial.sp.toNat)
    (stackAlignment : initial.sp.toNat % 16 = 0) (imageAlignment : initial.pc.toNat % 8 = 0)
    (registers : WorkingRegisters initial before)
    (pc : before.pc = initial.pc + BitVec.ofNat 64 (Call.squareRoot.offset - 16)) :
    let s := Call.squareRoot.enteredState before
    160 ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0 ∧ (s.readReg64 .lr).toNat % 4 = 0 ∧
      (leftInput s).base.toNat % 8 = 0 ∧ (publicInput s).base.toNat % 8 = 0 ∧
      (constants s).base.toNat % 8 = 0 ∧ (destination s).base.toNat % 8 = 0 := by
  let s := Call.squareRoot.enteredState before
  have entered : CallEntered .squareRoot initial.pc before s := Call.squareRoot.entered _ _ pc
  have last := entered.stack.trans registers.stack
  have sizeEq := frame_base_end initial.sp 288 (by omega)
  have stackAligned :
      (initial.sp - 288#64).toNat % 16 = 0 :=
    stackRegion_aligned initial.sp 288 stackAlignment (by decide) (by omega)
  have stack8 : before.sp.toNat % 8 = 0 := by rw [registers.stack]; omega
  have rip4 : initial.pc.toNat % 4 = 0 := by omega
  have args := Call.squareRoot.uses_slots pc registers
  refine ⟨by rw [last]; omega, by rwa [last], ?_, ?_, ?_, ?_, ?_⟩
  · rw [entered.link]
    exact alignedOffset _ _ 4 (by decide) rip4 (by decide)
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [entered.x1, Call.arguments]
    exact alignedOffset _ 32 8 (by decide) stack8 (by decide)
  · change (s.readReg64 .x2).toNat % 8 = 0
    rw [entered.x2, args]
    change (initial.pc + BitVec.ofNat 64 exponentOffset).toNat % 8 = 0
    exact alignedOffset _ _ 8 (by decide) imageAlignment (by decide)
  · change (s.readReg64 .x3).toNat % 8 = 0
    rw [entered.x3, registers.table]
    exact alignedOffset _ modulusOffset 8 (by decide) imageAlignment (by decide)
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [entered.x0, Call.arguments]
    exact alignedOffset _ 64 8 (by decide) stack8 (by decide)

def powerEntry (s : State) := Call.squareRoot.enteredState s

theorem power_resources {initial before : State}
    (fields : FieldResources initial before)
    (pc : before.pc = initial.pc + BitVec.ofNat 64 (Call.squareRoot.offset - 16))
    (live : before.status = .Running) (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem)
    (size : 448 ≤ initial.sp.toNat)
    (stackAlignment : initial.sp.toNat % 16 = 0) (imageAlignment : initial.pc.toNat % 8 = 0)
    (radicand : (LimbSlot.radicand.contents initial before).value < prime)
    (one : (LimbSlot.montgomeryOne.contents initial before).value = encodeMont prime 1) :
    PowerResources initial (powerEntry before) := by
  let actual := powerEntry before
  have link : CallEntered .squareRoot initial.pc before actual := Call.squareRoot.entered _ _ pc
  have args := Call.squareRoot.uses_slots pc fields.registers
  have tableAddress : before.readReg64 .x28 = initial.pc + BitVec.ofNat 64 modulusOffset :=
    fields.registers.table
  have shape := power_geometry pc fields.registers.stack tableAddress
  have aligned := call_alignment size stackAlignment imageAlignment fields.registers pc
  have modVal : modulusValue actual = prime := by
    change (readLimbs actual.mem (actual.readReg64 .x3)).value = prime
    rw [link.memory, link.x3, fields.registers.table]
    exact fields.modulusWord
  have modulusInverse : inverseWord actual = 0xd838091dd2253531 := by
    change (actual.mem.read64 (actual.readReg64 .x3 + 32#64)).toNat = _
    rw [link.memory, link.x3, fields.registers.table, fields.inverseWord]
    rfl
  refine ⟨shape, link.live.trans live, link.pc, ?_, ?_, aligned.1, aligned.2.1, aligned.2.2.1,
    aligned.2.2.2.1, aligned.2.2.2.2.1, aligned.2.2.2.2.2.1, aligned.2.2.2.2.2.2,
    ?_, ?_, fields.frameImage, ?_, ?_, ?_⟩
  · rw [link.memory]
    exact loaded (.arithmetic .pow)
  · rw [link.memory]
    exact loaded (.arithmetic .mul)
  · rw [link.memory]
    exact fields.frame
  · rw [link.memory]
    exact fields.image
  · rw [modVal, modulusInverse]
    exact modulus_inverse
  · change (readLimbs actual.mem (actual.readReg64 .x1)).value < modulusValue actual
    rw [modVal, link.memory, link.x1, args]
    exact radicand
  · rw [modVal, link.memory, link.x3, tableAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact one

attribute [local irreducible] Invocation.returned Invocation.trace PowerResources.invocation

set_option maxHeartbeats 5000000 in
structure CandidateReady (initial before after : State) (x : Nat) : Prop where
  fields : FieldResources initial after
  pc : after.pc = initial.pc + BitVec.ofNat 64 (Call.squareY.offset - 16)
  live : after.status = .Running
  parity : after.readReg64 .x21 = before.readReg64 .x21
  candidate : (LimbSlot.candidate.contents initial after).value = encodeMont prime (rootCandidate x)
  shared : ∀ p, (wrapperScope initial).protected p →
    ¬ (stack (powerEntry before)).Contains p → ¬ (destination (powerEntry before)).Contains p →
    after.mem.cells p = before.mem.cells p

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem power_path_exact {initial original before : State} (entry : LiftEntry initial)
    {x : Nat} (state : RadicandReady initial original before x)
    (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem)
    (one : (LimbSlot.montgomeryOne.contents initial before).value = encodeMont prime 1)
    (exponent : (LimbSlot.exponent.contents initial before).value = sqrtExponent) :
    ∃ (power : Invocation (powAddress initial.pc)) (after : State),
      LinkedExecution (images initial.pc) before (Call.squareRoot.headEvents before ++ power.trace) after ∧
      (Call.squareRoot.headEvents before ++ power.trace).length ≤ 115755 ∧ CandidateReady initial before after x ∧
      CPUProjection power.cpu = CPUProjection (powerEntry before) ∧ exponentInput power.cpu = sqrtExponent := by
  let actual := powerEntry before
  have link : CallEntered .squareRoot initial.pc before actual :=
    Call.squareRoot.entered _ _ state.pc
  have initialPath := Call.squareRoot.head_path state.pc (loaded .lift) state.live
  have radicand : (LimbSlot.radicand.contents initial before).value < prime := by
    rw [state.radicand]
    exact Nat.mod_lt _ prime_pos
  have r := power_resources state.resources state.pc state.live loaded entry.entryGeometry.stackSize
    entry.entryGeometry.stackAlignment entry.imageAlignment radicand one
  have args := Call.squareRoot.uses_slots state.pc state.resources.registers
  have modulusValue : modulusValue actual = prime := by
    change (readLimbs actual.mem (actual.readReg64 .x3)).value = _
    rw [link.memory, link.x3, state.resources.registers.table]
    exact state.resources.modulusWord
  have leftValue : originalBase actual = encodeMont prime (rhs x) := by
    change (readLimbs actual.mem (actual.readReg64 .x1)).value = _
    rw [link.memory, link.x1, args]
    exact state.radicand
  have expValue : exponentInput actual = sqrtExponent := by
    change (readLimbs actual.mem (actual.readReg64 .x2)).value = _
    rw [link.memory, link.x2, args]
    exact exponent
  obtain ⟨after, child, effect, root⟩ :=
    r.scheduled_candidate (idle (wrapperScope initial)) 0 x modulusValue leftValue expValue
  have cpu := r.invocation_cpu
  have nativeStart : CPUProjection r.invocation.cpu = CPUProjection actual := by
    rw [cpu]
    exact Child.pow.view_projection initial.pc actual
  have running : after.status = .Running := (congrArg State.status effect.cpu).symm.trans r.invocation.returned_status
  have childPath := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution child running
  have fullPath := initialPath.append childPath
  have nativeSP : after.sp = before.sp :=
    (congrArg State.sp effect.cpu).symm.trans (r.invocation.returned_stack.trans ((congrArg State.sp nativeStart).trans link.stack))
  have saved := power_keeps_wrapper_registers r.invocation
  have keptOutput : after.readReg64 .x19 = before.readReg64 .x19 :=
    (congrArg (·.readReg64 .x19) effect.cpu).symm.trans (saved.1.trans ((congrArg (·.readReg64 .x19) nativeStart).trans link.x19))
  have keptParity : after.readReg64 .x21 = before.readReg64 .x21 :=
    (congrArg (·.readReg64 .x21) effect.cpu).symm.trans (saved.2.1.trans ((congrArg (·.readReg64 .x21) nativeStart).trans link.x21))
  have keptTable : after.readReg64 .x28 = before.readReg64 .x28 :=
    (congrArg (·.readReg64 .x28) effect.cpu).symm.trans (saved.2.2.trans ((congrArg (·.readReg64 .x28) nativeStart).trans link.x28))
  have bytes (p : Word) (hit : (wrapperScope initial).protected p)
      (awayStack : ¬ (stack actual).Contains p) (awayDest : ¬ (destination actual).Contains p) :
      after.mem.cells p = before.mem.cells p := by
    have saved := effect.frame p hit (fun h => h.elim awayStack awayDest)
    rw [link.memory] at saved
    exact saved
  have imageBytes (p : Word) (inside : (linkedRegion initial.pc).Contains p) :
      after.mem.cells p = before.mem.cells p := by
    apply bytes p (.inl (.inl inside))
    · intro hit
      exact entry.stackImage p ⟨regionSlice_inside _ 0 160 r.frame.toReadable.valid
        (by change _ ≤ 448; decide) p (r.geometry.work ▸ hit), inside⟩
    · intro hit
      exact entry.stackImage p ⟨regionSlice_inside _ 224 32 r.frame.toReadable.valid
        (by change _ ≤ 448; decide) p (r.geometry.result ▸ hit), inside⟩
  have keep_reads {span : Region} (h : Readable before.mem span) : Readable after.mem span :=
    ⟨h.valid, fun p hit => Discv5.MessageDecrypt.ARM64.LinkedExecution.keeps_read fullPath p 1 (h.bytes p hit)⟩
  have keep_writes {span : Region} (h : Writable before.mem span) : Writable after.mem span :=
    ⟨keep_reads h.toReadable, fun p hit =>
      Discv5.MessageDecrypt.ARM64.LinkedExecution.keeps_write fullPath p (h.writes p hit)⟩
  have field : FieldResources initial after := by
    refine ⟨⟨nativeSP.trans state.resources.registers.stack, keptOutput.trans state.resources.registers.output,
      keptTable.trans state.resources.registers.table⟩, keep_writes state.resources.frame,
      keep_writes state.resources.output, keep_reads state.resources.image, entry.stackImage, entry.pointImage, ?_, ?_⟩
    · have same := read_limbs_on entry.image.valid imageBytes modulusOffset
        (by change _ ≤ exponentOffset + 32; decide)
      change (readLimbs after.mem (initial.pc + BitVec.ofNat 64 modulusOffset)).value = _
      change readLimbs after.mem (initial.pc + BitVec.ofNat 64 modulusOffset) =
        readLimbs before.mem (initial.pc + BitVec.ofNat 64 modulusOffset) at same
      rw [same]
      exact state.resources.modulusWord
    · have same := read_word_on entry.image.valid imageBytes (modulusOffset + 32)
        (by change _ ≤ exponentOffset + 32; decide)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      exact same.trans state.resources.inverseWord
  have exponentView : exponentInput r.invocation.cpu = sqrtExponent := by
    rw [cpu]
    exact expValue
  refine ⟨r.invocation, after, fullPath, ?_, ⟨field, ?_, running, keptParity, ?_, bytes⟩, nativeStart, exponentView⟩
  · simp only [List.length_append, Call.head_length]
    have cost := r.invocation.trace_bound
    omega
  · exact (congrArg State.pc effect.cpu).symm.trans (r.invocation.returned_pc.trans ((congrArg (·.readReg64 .lr) nativeStart).trans link.link))
  · rw [link.x0, args] at root
    exact root

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem power_path {initial original before : State} (entry : LiftEntry initial)
    {x : Nat} (state : RadicandReady initial original before x)
    (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem)
    (one : (LimbSlot.montgomeryOne.contents initial before).value = encodeMont prime 1)
    (exponent : (LimbSlot.exponent.contents initial before).value = sqrtExponent) :
    ∃ events after, LinkedExecution (images initial.pc) before events after ∧
      events.length ≤ 115755 ∧ CandidateReady initial before after x := by
  obtain ⟨power, after, run, cost, result, _, _⟩ := power_path_exact entry state loaded one exponent
  exact ⟨Call.squareRoot.headEvents before ++ power.trace, after, run, cost, result⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
