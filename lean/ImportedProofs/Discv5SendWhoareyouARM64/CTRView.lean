import ImportedProofs.Discv5SendWhoareyouARM64.PermissionView

set_option maxRecDepth 8192

namespace Discv5.SendWhoareyou.ARM64

open Crypto.AES128CTR.ARM64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Reference (ByteList AES128Key)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLib.Cryptography.Aes (Block)

structure MaskEntry (base : BitVec 64) where
  cpu : Arm64.State
  key : AES128Key
  counter : Block
  input : ByteList
  regions : WrapperSuccessRegions cpu 72 72
  inputLayout : input.WellFormed
  inputSize : input.size ≤ 72
  inputEncoding : EncodedByteList cpu.mem (cpu.readReg64 .x2) input
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec
  counterEncoding : ∀ i : Fin 16, cpu.mem.read8 (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = counter[i].toBitVec
  pc : cpu.pc = CtrRoutine.wrapper.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  returnOutside : ∀ routine : CtrRoutine, (routine.program base).fetch (cpu.readReg64 .lr) = none

abbrev MaskEntry.scope {base : BitVec 64} (entry : MaskEntry base) := wrapperScope base entry.cpu 72 72

noncomputable def MaskEntry.view {base : BitVec 64} (entry : MaskEntry base) : Arm64.State :=
  { entry.cpu with mem := borrowMemory entry.scope entry.cpu.mem }

private theorem viewRegions {base : BitVec 64} (entry : MaskEntry base) :
    WrapperSuccessRegions entry.view 72 72 := by
  have r := entry.regions
  refine ⟨r.available, r.aligned, r.inputValid, r.outputValid, r.keyValid, r.counterValid,
    ?_, ?_, ?_, r.stackInput, r.stackOutput, r.stackKey, r.stackCounter, r.outputInput,
    r.outputCounter, r.outputKey, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [MaskEntry.view, wrapperPayloadOffset, borrow_read64] using r.inputHeader
  · simpa only [MaskEntry.view, wrapperPayloadOffset, inputCount, borrow_read64] using r.inputLength
  · simpa only [MaskEntry.view, outputCapacity, borrow_read64] using r.capacity
  · intro p h
    exact (borrow_readable entry.scope _ _ (.inr (.inl h))).trans (r.stackRead p h)
  · intro p h
    exact (borrow_writable entry.scope _ _ (.inl h)).trans (r.stackWrite p h)
  · intro p h
    exact (borrow_readable entry.scope _ _ (.inl (.inl h))).trans (r.keyRead p h)
  · intro p h
    exact (borrow_readable entry.scope _ _ (.inl (.inr (.inl h)))).trans (r.counterRead p h)
  · intro p h
    exact (borrow_readable entry.scope _ _ (.inl (.inr (.inr (.inl h))))).trans (r.inputRead p h)
  · intro p h
    exact (borrow_readable entry.scope _ _ (.inr (.inr h))).trans (r.outputRead p h)
  · intro p h
    exact (borrow_writable entry.scope _ _ (.inr h)).trans (r.outputWrite p h)

private theorem wordWidths (routine : CtrRoutine) : routine.bytes.all (fun word => word.size == 4) = true := by
  cases routine <;> decide +kernel

private theorem foldWidth (words : List (Array UInt8)) (initial : Array UInt8)
    (each : words.all (fun word => word.size == 4) = true) :
    (words.foldl (· ++ ·) initial).size = initial.size + 4 * words.length := by
  induction words generalizing initial with
  | nil => simp
  | cons word words ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at each
    simp only [List.foldl_cons, ih (initial ++ word) each.2, Array.size_append, each.1, List.length_cons]
    omega

theorem routineSize (routine : CtrRoutine) (base : BitVec 64) :
    (routine.program base).code.length = 4 * routine.bytes.length := by
  simp only [CtrRoutine.program, Crypto.Poly1305.ARM64.routineImage,
    Crypto.HMACSHA256.ARM64.programAt, List.length_map, Array.length_toList,
    foldWidth _ _ (wordWidths routine), Array.size_empty, Nat.zero_add]

theorem literalSize (base : BitVec 64) : (literalProgram base).code.length = literals.size := by
  simp [literalProgram, Crypto.HMACSHA256.ARM64.programAt]

private theorem viewCode {base : BitVec 64} (entry : MaskEntry base) : CtrCodeLoaded base entry.view.mem := by
  intro routine
  let program := routine.program base
  have loaded := entry.code routine
  apply borrow_code _ _ program loaded
  intro i hi
  have within := (codeLoaded_iff.mp loaded).2.1
  change (routine.address base).toNat + (routine.program base).code.length ≤ 2^64 at within
  change i < (routine.program base).code.length at hi
  rw [routineSize] at within hi
  exact .inl (.inr (.inr (.inr (.inl ⟨routine,
    caller_region_contains_offset ⟨routine.address base, 4 * routine.bytes.length⟩ within i hi⟩))))

private theorem viewLiterals {base : BitVec 64} (entry : MaskEntry base) : CtrLiteralsLoaded base entry.view.mem := by
  let program := literalProgram base
  have loaded := entry.literals
  apply borrow_code _ _ program loaded
  intro i hi
  have within := (codeLoaded_iff.mp loaded).2.1
  change (literalAddress base).toNat + (literalProgram base).code.length ≤ 2^64 at within
  change i < (literalProgram base).code.length at hi
  rw [literalSize] at within hi
  exact .inl (.inr (.inr (.inr (.inr (caller_region_contains_offset ⟨literalAddress base, literals.size⟩ within i hi)))))

noncomputable def MaskEntry.invocation {base : BitVec 64} (entry : MaskEntry base) : WrapperInvocation base where
  cpu := entry.view
  key := entry.key
  counter := entry.counter
  input := entry.input
  inputExtent := 72
  outputExtent := 72
  regions := viewRegions entry
  outputHeader := by decide
  inputLayout := entry.inputLayout
  inputSize := entry.inputSize
  inputEncoding := ⟨(borrow_read64 _ _ _).trans entry.inputEncoding.size,
    (borrow_read64 _ _ _).trans entry.inputEncoding.offset,
    (borrow_read64 _ _ _).trans entry.inputEncoding.count,
    fun i => (borrow_read8 _ _ _).trans (entry.inputEncoding.bytes i)⟩
  keyEncoding i := (borrow_read8 _ _ _).trans (entry.keyEncoding i)
  counterEncoding i := (borrow_read8 _ _ _).trans (entry.counterEncoding i)
  pc := entry.pc
  live := entry.live
  code := viewCode entry
  literals := viewLiterals entry
  permissions := borrow_permissions _ _

end Discv5.SendWhoareyou.ARM64
