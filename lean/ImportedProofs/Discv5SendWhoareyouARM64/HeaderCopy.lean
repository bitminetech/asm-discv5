import ImportedProofs.Discv5SendWhoareyouARM64.Layout
import Proofs.Discv5SessionPutARM64CopyEntryTransfer

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset canRead_write64)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Discv5.Copy.ARM64 (Within readBytes destination source size continuation)

set_option maxRecDepth 8192

theorem contains_iff_within (reg : Region) (valid : reg.Valid) (a : Address) :
    reg.Contains a ↔ Within reg.base reg.bytes a := by
  constructor
  · intro ⟨low, high⟩
    have delta : (a - reg.base).toNat = a.toNat - reg.base.toNat := by
      rw [BitVec.toNat_sub]
      have bound := a.isLt
      have expanded : 2^64 - reg.base.toNat + a.toNat = (a.toNat - reg.base.toNat) + 2^64 := by
        have := reg.base.isLt
        omega
      rw [expanded, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨(a - reg.base).toNat, by rw [delta]; omega, (address_reconstruct _ _).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact caller_region_contains_offset reg valid i hi

private theorem frame_unchanged (s : State) (p : Address)
    (outside : ¬ Within (s.sp - 96#64) 96 p) : (frameMem s 96#64).cells p = s.mem.cells p := by
  apply writeWords_outside
  by_contra! hit
  exact outside ⟨_, hit, (address_reconstruct _ _).symm⟩

theorem headerPrepared_memory (s : State) :
    (headerPrepared s).mem = listHeader (listHeader (frameMem s 96#64) (maskInput (s.readReg64 .x0))
      72#64 47#64) (maskOutput (s.readReg64 .x0)) 72#64 0#64 := by
  simp only [headerPrepared, Crypto.HMACSHA256.ARM64.enteredState, State.setMem, State.setPC, State.writeReg64]

theorem headerPrepared_cells (s : State) (p : Address)
    (frame : ¬ Within (s.sp - 96#64) 96 p)
    (input : ¬ Within (maskInput (s.readReg64 .x0)) 24 p)
    (output : ¬ Within (maskOutput (s.readReg64 .x0)) 24 p) :
    (headerPrepared s).mem.cells p = s.mem.cells p := by
  rw [headerPrepared_memory]
  exact (listHeader_outside _ _ _ _ p output).trans
    ((listHeader_outside _ _ _ _ p input).trans (frame_unchanged s p frame))

theorem scratch_span (s : State) (loan : ScratchLoan s) {offset width : Nat}
    (fit : offset + width ≤ 65536) (p : Address)
    (held : Within (s.readReg64 .x0 + BitVec.ofNat 64 offset) width p) : (scratch s).Contains p := by
  obtain ⟨i, inside, rfl⟩ := held
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (scratch s) loan.valid (offset + i) (by change offset + i < 65536; omega)

theorem preparedSlot_stable (s : State) (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s)
    (stackApart : (slot s).Disjoint (stack s)) (scratchApart : (slot s).Disjoint (scratch s))
    (p : Address) (held : (slot s).Contains p) : (headerPrepared s).mem.cells p = s.mem.cells p := by
  apply headerPrepared_cells
  · exact fun h => stackApart p ⟨held, frame_inside s stackLoan p h⟩
  · exact fun h => scratchApart p ⟨held, scratch_span s scratchLoan (offset := 11016) (by decide) p h⟩
  · have offset : maskOutput (s.readReg64 .x0) = s.readReg64 .x0 + BitVec.ofNat 64 11096 := by
      unfold maskOutput maskInput
      rw [BitVec.add_assoc]
      rfl
    rw [offset]
    exact fun h => scratchApart p ⟨held, scratch_span s scratchLoan (offset := 11096) (by decide) p h⟩

theorem preparedHeader_bytes {s : State} {challenge : Challenge} (slotLoan : ChallengeLoan s challenge)
    (stable : ∀ p, (slot s).Contains p → (headerPrepared s).mem.cells p = s.mem.cells p) :
    readBytes (headerPrepared s).mem (s.readReg64 .x1 + 88#64) 47 = challenge.headerBytes.map UInt8.toBitVec := by
  apply Eq.trans _ slotLoan.header
  apply readBytes_preserved
  intro p held
  obtain ⟨i, hi, rfl⟩ := held
  apply stable
  rw [show 88#64 = BitVec.ofNat 64 88 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (slot s) slotLoan.valid (88 + i) (by change 88 + i < 136; omega)

theorem copied_header {initial : State} (target : Address) (challenge : Challenge)
    (entry : Discv5.Copy.ARM64.Entry (called (headerPrepared initial) target))
    (bytes : readBytes (headerPrepared initial).mem (initial.readReg64 .x1 + 88#64) 47 =
      challenge.headerBytes.map UInt8.toBitVec) :
    ∃ out events, Discv5.Copy.ARM64.Completed (called (headerPrepared initial) target) out events ∧
      out.pc = initial.pc + 108#64 ∧ out.sp = initial.sp - 96#64 ∧
      out.readReg64 .x19 = initial.readReg64 .x1 ∧
      out.readReg64 .x20 = maskInput (initial.readReg64 .x0) ∧
      out.readReg64 .x21 = maskOutput (initial.readReg64 .x0) ∧
      out.readReg64 .x28 = initial.readReg64 .x0 ∧
      readBytes out.mem (maskInput (initial.readReg64 .x0) + 24#64) 47 =
        challenge.headerBytes.map UInt8.toBitVec ∧
      (∀ p, ¬ Within (maskInput (initial.readReg64 .x0) + 24#64) 47 p →
        out.mem.cells p = (headerPrepared initial).mem.cells p) ∧
      (∀ p, out.mem.perm p = (headerPrepared initial).mem.perm p) := by
  let pre := called (headerPrepared initial) target
  have args := header_args initial target
  change _ ∧ _ ∧ _ ∧ continuation pre = _ ∧ destination pre = _ ∧ source pre = _ ∧ size pre = _ ∧ _ at args
  obtain ⟨_, _, sp, resume, dst, src, len, slotPtr, inputPtr, outputPtr, scratchPtr⟩ := args
  obtain ⟨out, events, ran, _, pc, abi, _, output, _, frame, perms⟩ := linked_copy entry
  have spSame := congrArg State.sp abi
  change out.sp = pre.sp at spSame
  have reg (r : BitVec 5) (higher : 4 ≤ r.toNat) : out.readReg64 (.gpr r) = pre.readReg64 (.gpr r) :=
    copy_kept pre out abi higher
  change readBytes out.mem (destination pre) (size pre) = readBytes pre.mem (source pre) (size pre) at output
  rw [dst, len, src] at output
  exact ⟨out, events, ran, pc.trans resume, spSame.trans sp, (reg 19#5 (by decide)).trans slotPtr,
    (reg 20#5 (by decide)).trans inputPtr, (reg 21#5 (by decide)).trans outputPtr,
    (reg 28#5 (by decide)).trans scratchPtr, output.trans bytes,
    fun p h => frame p (by rwa [dst, len]), perms⟩

structure CopyImageLoan (target : Address) (s : State) : Prop where
  loaded : Discv5.Copy.ARM64.ImageLoaded target s.mem
  valid : (⟨target, 48⟩ : Region).Valid
  stackApart : (⟨target, 48⟩ : Region).Disjoint (stack s)
  scratchApart : (⟨target, 48⟩ : Region).Disjoint (scratch s)

private theorem before_input_header (s : State) (i : Nat) (h : i < 47) :
    let a := maskInput (s.readReg64 .x0) + 24#64 + BitVec.ofNat 64 i
    ¬ Within (maskInput (s.readReg64 .x0)) 24 a ∧ ¬ Within (maskOutput (s.readReg64 .x0)) 24 a := by
  let ptr := maskInput (s.readReg64 .x0)
  have delta (x y : Nat) (hx : x < 2^64) (hy : y < 2^64)
      (same : ptr + BitVec.ofNat 64 x = ptr + BitVec.ofNat 64 y) : x = y := by
    rw [BitVec.add_right_inj] at same
    have nat := congrArg BitVec.toNat same
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using nat
  change ¬ Within ptr 24 (ptr + 24#64 + BitVec.ofNat 64 i) ∧
    ¬ Within (ptr + 80#64) 24 (ptr + 24#64 + BitVec.ofNat 64 i)
  constructor
  · rintro ⟨j, hj, addr⟩
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add] at addr
    have := delta _ _ (by omega) (by omega) addr
    omega
  · rintro ⟨j, hj, addr⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at addr
    have := delta _ _ (by omega) (by omega) addr
    omega

theorem header_copy_entry (s : State) (target : Address) (challenge : Challenge)
    (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s) (challengeLoan : ChallengeLoan s challenge)
    (stableSlot : ∀ p, (slot s).Contains p → (headerPrepared s).mem.cells p = s.mem.cells p)
    (copyLoan : CopyImageLoan target s)
    (scratchStack : (scratch s).Disjoint (stack s)) (slotScratch : (slot s).Disjoint (scratch s))
    (running : s.status = .Running)
    (resumeAligned : (s.pc + 108#64).toNat % 4 = 0) (resumeExec : s.mem.canExec (s.pc + 108#64) 4 = true)
    (resumeStable : ∀ i < 4, let p := s.pc + 108#64 + BitVec.ofNat 64 i
      (headerPrepared s).mem.cells p = s.mem.cells p)
    (resumeOutside : ¬ Within target 48 (s.pc + 108#64)) :
    Discv5.Copy.ARM64.Entry (called (headerPrepared s) target) := by
  let child := called (headerPrepared s) target
  have params := header_args s target
  change child.pc = _ ∧ child.status = _ ∧ child.sp = _ ∧ continuation child = _ ∧
    destination child = _ ∧ source child = _ ∧ size child = _ ∧ _ at params
  obtain ⟨pc, status, sp, ret, dst, src, width, _⟩ := params
  have sourceFits : (⟨s.readReg64 .x1 + 88#64, 47⟩ : Region).Valid :=
    Crypto.HMACSHA256.regionSlice_valid (slot s) 88 47 challengeLoan.valid (by change 88 + 47 ≤ 136; decide)
  have destFits : (⟨maskInput (s.readReg64 .x0) + 24#64, 47⟩ : Region).Valid := by
    have ptr : maskInput (s.readReg64 .x0) + 24#64 = s.readReg64 .x0 + BitVec.ofNat 64 11040 := by
      unfold maskInput
      rw [BitVec.add_assoc]
      rfl
    rw [ptr]
    exact Crypto.HMACSHA256.regionSlice_valid (scratch s) 11040 47 scratchLoan.valid (by change 11040 + 47 ≤ 65536; decide)
  have intoSrc (p : Address) (h : Within (s.readReg64 .x1 + 88#64) 47 p) : (slot s).Contains p := by
    obtain ⟨i, hi, rfl⟩ := h
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 88 = 88#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (slot s) challengeLoan.valid _ (by change 88 + i < 136; omega)
  have intoDst (p : Address) (h : Within (maskInput (s.readReg64 .x0) + 24#64) 47 p) : (scratch s).Contains p := by
    apply scratch_span s scratchLoan (offset := 11040) (width := 47) (by decide) p
    change Within ((s.readReg64 .x0 + 11016#64) + 24#64) 47 p at h
    rwa [BitVec.add_assoc] at h
  have aligned : child.sp.toNat % 16 = 0 := by
    rw [sp, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    change (2^64 - 96 + s.sp.toNat) % 16 = 0
    rw [Nat.add_mod, stackLoan.aligned]
  have copyEntry : Discv5.Copy.ARM64.Entry (child.setMem s.mem) := by
    apply copy_entry
    · rw [show (child.setMem s.mem).pc = target from pc]
      exact copyLoan.loaded
    · exact status.trans running
    · exact aligned
    · change (continuation child).toNat % 4 = 0
      rwa [ret]
    · change s.mem.canExec (continuation child) 4 = true
      rwa [ret]
    · change ¬ Within child.pc 48 (continuation child)
      rwa [pc, ret]
    · change child.pc.toNat + 48 ≤ 2^64
      rw [pc]
      exact copyLoan.valid
    · change (destination child).toNat + size child ≤ 2^64
      rw [dst, width]
      exact destFits
    · change (source child).toNat + size child ≤ 2^64
      rw [src, width]
      exact sourceFits
    · change s.mem.canWrite (destination child) (size child) = true
      rw [dst, width, maskInput, BitVec.add_assoc]
      exact scratch_writes s scratchLoan 11040 47 (by decide)
    · change s.mem.canRead (source child) (size child) = true
      rw [src, width]
      exact Crypto.ARM64.Imported.caller_region_read _ _ challengeLoan.valid challengeLoan.read 88 47 (by change 88 + 47 ≤ 136; decide)
    · intro p inCode inDest
      change Within child.pc 48 p at inCode
      change Within (destination child) (size child) p at inDest
      rw [pc] at inCode
      rw [dst, width] at inDest
      exact copyLoan.scratchApart p ⟨(contains_iff_within _ copyLoan.valid _).mpr inCode, intoDst p inDest⟩
    · intro p inSource inDest
      change Within (source child) (size child) p at inSource
      change Within (destination child) (size child) p at inDest
      rw [src, width] at inSource
      rw [dst, width] at inDest
      exact slotScratch p ⟨intoSrc p inSource, intoDst p inDest⟩
  apply Discv5.SessionPut.ARM64.copy_entry_from_original_cells s child copyEntry
  · intro i hi
    rw [show child.readReg64 .x1 = source child from rfl, src]
    change (headerPrepared s).mem.cells _ = _
    apply stableSlot
    exact intoSrc _ ⟨i, by rwa [← width], rfl⟩
  · intro i hi
    rw [show child.readReg64 .x0 = destination child from rfl, dst]
    rw [width] at hi
    let p := maskInput (s.readReg64 .x0) + 24#64 + BitVec.ofNat 64 i
    have destinationScratch : (scratch s).Contains p := intoDst _ ⟨i, hi, rfl⟩
    obtain ⟨inHeader, outHeader⟩ := before_input_header s i hi
    exact headerPrepared_cells s p (fun inStack => scratchStack p ⟨destinationScratch, frame_inside s stackLoan p inStack⟩)
      inHeader outHeader
  · intro i hi
    rw [ret]
    exact resumeStable i hi
  · intro i j hj
    rw [pc]
    let ptr := target + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j
    have hc : (⟨target, 48⟩ : Region).Contains ptr := by
      apply (contains_iff_within _ copyLoan.valid _).mpr
      refine ⟨4 * i.val + j, by change 4 * i.val + j < 48; have := i.isLt; omega, ?_⟩
      simp only [ptr, BitVec.ofNat_add, BitVec.add_assoc]
    apply headerPrepared_cells
    · exact fun h => copyLoan.stackApart ptr ⟨hc, frame_inside s stackLoan ptr h⟩
    · exact fun h => copyLoan.scratchApart ptr ⟨hc, scratch_span s scratchLoan (offset := 11016) (by decide) ptr h⟩
    · exact fun h => copyLoan.scratchApart ptr ⟨hc, scratch_span s scratchLoan (offset := 11096) (width := 24) (by decide) ptr
        (by unfold maskOutput maskInput at h; rw [BitVec.add_assoc] at h; exact h)⟩

end Discv5.SendWhoareyou.ARM64
