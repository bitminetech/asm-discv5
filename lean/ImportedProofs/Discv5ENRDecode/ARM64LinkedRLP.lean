import ImportedProofs.Discv5ENRDecode.ARM64RLPInput
import ImportedProofs.Discv5ENRDecode.ARM64RLPCall

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.Baseline (Region Authority)
open Rlp.Layout
open Rlp.Baseline (Placement)
open Discv5.Zero.ARM64 (fill Within fill_outside)

set_option maxRecDepth 8192

/-- Clearing the result and publishing the scratch table size leave every
byte of the independently bounded input allocation unchanged. -/
theorem initializeRLPInput {m : Memory} {encoded items : Region} {off : Nat}
    {bytes : ByteArray} {dst : BitVec 64}
    (input : EncodedAt m encoded off bytes)
    (outApart : ∀ addr, encoded.Contains addr → ¬ Within dst 3208 addr)
    (tableApart : ∀ addr, encoded.Contains addr → ∀ i < 8,
      addr ≠ items.base + BitVec.ofNat 64 i) :
    EncodedAt ((fill m dst 3208).write64 items.base 9624) encoded off bytes := by
  apply input.congr
  intro addr inside
  have same := writeWord_outside (fill m dst 3208) items.base addr (value := 9624) (tableApart addr inside)
  have cleared := fill_outside m dst addr (outApart addr inside)
  simp only [Memory.read8, same, cleared]

/-- The table extent comes from the caller's scratch grant, and its size
word comes from the real ARM64 store preceding the linked call. -/
theorem initializeRLPTable {m : Memory} {items : Region}
    (valid : items.Valid) (align : items.base.toNat % 8 = 0) (capacity : items.bytes = 9624) :
    Sized (m.write64 items.base 9624).read8 items := by
  refine ⟨valid, align, by omega, ?_⟩
  rw [capacity]
  simpa using Rlp.Layout.write_word_at m items.base 0 9624 (by decide)

set_option maxHeartbeats 500000 in
/-- The serial path from the ENR admission block, through the actual BL
and checked RLP parser, back to the caller's continuation at byte 120. -/
theorem runLinkedRLP {base : BitVec 64} {target : Image.Callee → BitVec 64}
    {encoded items : Region} {off : Nat} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {s : State} {zeroImm rlpImm : BitVec 26}
    (input : EncodedAt s.mem encoded off bytes) (itemsValid : items.Valid)
    (itemsAlign : items.base.toNat % 8 = 0) (capacity : items.bytes = RLPDecode.Site.enr.itemsSize)
    (admitted : RLPDecode.Site.enr.admits bytes)
    (inputPtr : s.readReg64 .x0 = encoded.base)
    (scratchPtr : s.readReg64 .x1 + 480 = items.base)
    (pc : s.pc = base + 0x1c) (live : s.status = .Running)
    (loaded : (Image.program base target).CodeLoaded s.mem)
    (scratch : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (enough : 10240 ≤ (s.mem.read64 (s.readReg64 .x1)).toNat)
    (count : s.mem.canRead (encoded.base + 16) 8 = true)
    (offset : s.mem.canRead (encoded.base + 8) 8 = true)
    (descriptor : s.mem.canWrite items.base 8 = true)
    (outWrite : s.mem.canWrite (s.readReg64 .x2) 3208 = true)
    (zeroImage : Discv5.Zero.ARM64.ImageLoaded (target .zero) s.mem)
    (zeroReturn : ZeroLink base target)
    (validOut : (s.readReg64 .x2).toNat + 3208 ≤ 2 ^ 64)
    (stackAligned : s.sp.toNat % 16 = 0)
    (zeroApart : Discv5.Zero.ARM64.Away (target .zero) (s.readReg64 .x2) 3208)
    (imageApart : ∀ i < (Image.program base target).code.length,
      ¬ Within (s.readReg64 .x2) 3208 (base + BitVec.ofNat 64 i))
    (outApart : ∀ addr, encoded.Contains addr → ¬ Within (s.readReg64 .x2) 3208 addr)
    (tableApart : ∀ addr, encoded.Contains addr → ∀ i < 8,
      addr ≠ items.base + BitVec.ofNat 64 i)
    (tableCallerApart : ∀ i < (Image.program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ items.base + BitVec.ofNat 64 j)
    (codeOutputApart : ∀ i < (Rlp.ARM64.program p.code.base).code.length,
      ¬ Within (s.readReg64 .x2) 3208 (p.code.base + BitVec.ofNat 64 i))
    (codeTableApart : ∀ i < (Rlp.ARM64.program p.code.base).code.length, ∀ j < 8,
      p.code.base + BitVec.ofNat 64 i ≠ items.base + BitVec.ofNat 64 j)
    (placement : p.valid (.decode encoded items off bytes) auth)
    (stack : p.stack = ⟨s.sp, 0⟩)
    (callerLink : p.callerLink.bytes = 0)
    (rlpLoaded : (Rlp.ARM64.program p.code.base).CodeLoaded s.mem)
    (imageSize : p.code.bytes = Rlp.ARM64.imageBytes)
    (callee : target .rlpDecode = p.code.base)
    (returnPC : p.returnAddress = base + 0x78)
    (aligned : s.spAligned = true)
    (readable : ∀ addr, auth.readable addr → ¬items.Contains addr → s.mem.canRead addr 1 = true)
    (tablePerm : ∀ addr, items.Contains addr → (s.mem.perm addr).r = true)
    (inputRead : ∀ addr, encoded.Contains addr → s.mem.canRead addr 1 = true)
    (writable : ∀ addr, auth.writable addr → s.mem.canWrite addr 1 = true)
    (zeroDisp : target .zero - (base + 0x44) = zeroImm.signExtend 64 <<< 2)
    (rlpDisp : target .rlpDecode - (base + 0x74) = rlpImm.signExtend 64 <<< 2) :
    ∃ inside out, Steps (Image.program base target) s out ∧
      inside.mem = (fill s.mem (s.readReg64 .x2) 3208).write64 items.base 9624 ∧
      inside.sp = s.sp ∧
      inside.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off ∧
      inside.readReg64 .x19 = encoded.base ∧
      inside.readReg64 .x20 = s.readReg64 .x1 ∧
      inside.readReg64 .x21 = s.readReg64 .x2 ∧
      Rlp.ARM64.returned p inside out ∧
      (RLPDecode.Invocation.mk .enr encoded items off bytes admitted capacity (by simp)).resultAt
        out.mem.read8 (out.readReg64 .x0).toNat ∧
      (∀ addr, out.mem.perm addr = s.mem.perm addr) ∧
      (∀ addr, ¬ items.Contains addr → out.mem.cells addr = inside.mem.cells addr) ∧
      (∀ addr count, inside.mem.canRead addr count = true → out.mem.canRead addr count = true) ∧
      (∀ rows, Rlp.Reference.rlp_decode bytes items.bytes = .ok rows → ItemsAt out.mem.read8 items 24 rows →
        PublishedTable out.mem items rows) := by
  have countWord : s.mem.read64 (encoded.base + 16) = BitVec.ofNat 64 bytes.size :=
    Rlp.Layout.read_word_at input.countWord
  have bound : bytes.size < 2 ^ 64 := input.countWord.1
  have valid : let n := (s.mem.read64 (s.readReg64 .x0 + 16)).toNat; 0 < n ∧ n ≤ 300 := by
    dsimp only
    rw [inputPtr, countWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact admitted
  have headerApart (start : Nat) (fit : start + 8 ≤ 24) :
      ∀ i < 8, ¬ Within (s.readReg64 .x2) 3208
        (encoded.base + BitVec.ofNat 64 start + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply outApart
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ input.sized.1 _ (by
      have := input.fits
      have := input.lower
      omega)
  have countRead : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true :=
    congrArg (fun ptr => s.mem.canRead (ptr + 16) 8) inputPtr ▸ count
  have offRead : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true :=
    congrArg (fun ptr => s.mem.canRead (ptr + 8) 8) inputPtr ▸ offset
  have tableWrite : s.mem.canWrite (s.readReg64 .x1 + 480) 8 = true := scratchPtr ▸ descriptor
  have countApart : ∀ i < 8, ¬ Within (s.readReg64 .x2) 3208
      (s.readReg64 .x0 + 16 + BitVec.ofNat 64 i) := by
    rw [inputPtr]
    exact headerApart 16 (by decide)
  have offsetApart : ∀ i < 8, ¬ Within (s.readReg64 .x2) 3208
      (s.readReg64 .x0 + 8 + BitVec.ofNat 64 i) := by
    rw [inputPtr]
    exact headerApart 8 (by decide)
  have tableCodeApart : ∀ i < (Image.program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x1 + 480 + BitVec.ofNat 64 j := by
    rw [scratchPtr]
    exact tableCallerApart
  obtain ⟨inside, steps, mem, sp, running, call, link, enc, tab, wire, atInput, atScratch, atOut⟩ :=
    enterRLP (s := s) (target := target) (base := base) (zeroImm := zeroImm) (rlpImm := rlpImm)
      pc live loaded scratch enough countRead valid offRead tableWrite outWrite zeroImage
      zeroReturn validOut stackAligned zeroApart imageApart countApart offsetApart tableCodeApart zeroDisp rlpDisp
  rw [scratchPtr] at mem tab
  classical
  let paint (addr : BitVec 64) : Bool := decide (items.Contains addr)
  have outsidePaint (addr : BitVec 64) (outside : ¬ items.Contains addr) : paint addr = false := by
    simp [paint, outside]
  have exactInput : EncodedAt inside.mem encoded off bytes := by
    rw [mem]
    exact initializeRLPInput input outApart tableApart
  have exactTable : Sized inside.mem.read8 items := by
    rw [mem]
    exact initializeRLPTable itemsValid itemsAlign capacity
  have initPerm (addr : BitVec 64) : inside.mem.perm addr = s.mem.perm addr := by
    rw [mem, Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm,
      Discv5.Zero.ARM64.fill_perm]
  have initRead (addr : BitVec 64) (prior : s.mem.canRead addr 1 = true) :
      inside.mem.canRead addr 1 = true := by
    rw [mem]
    apply Crypto.ARM64.Imported.canRead_write64
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ prior
  have code := loadedAfterWordStore (value := 9624) (fillCode rlpLoaded codeOutputApart) codeTableApart
  rw [← mem] at code
  have ghostLoaded : (Rlp.ARM64.program p.code.base).CodeLoaded (eagerOn paint inside.mem) := by
    rw [Crypto.ARM64.Imported.codeLoaded_iff] at code ⊢
    obtain ⟨align, extent, bytes⟩ := code
    refine ⟨align, extent, fun i hi => ?_⟩
    have check := bytes i hi
    refine ⟨(eagerOn_read8 _ _ _).trans check.1, (eagerOn_perm _ _ _).trans check.2.1, ?_⟩
    have same := eagerOn_cells (paint := paint) (.inr check.2.2)
    simpa only [Memory.isLazyFree, same] using check.2.2
  have entry : RLPEntry encoded items off bytes p auth (inside.setMem (eagerOn paint inside.mem)) := by
    apply RLPEntry.atCall (s := inside.setMem (eagerOn paint inside.mem))
      (exactInput.congr (fun a _ => eagerOn_read8 paint inside.mem a))
      (show Sized (eagerOn paint inside.mem).read8 items from by
        have same : (eagerOn paint inside.mem).read8 = inside.mem.read8 :=
          funext (eagerOn_read8 paint inside.mem)
        rwa [same])
      placement (by change p.stack = ⟨inside.sp, 0⟩; rwa [sp]) callerLink running ghostLoaded imageSize
      (call.trans callee) (link.trans returnPC.symm)
      (by change inside.spAligned = true; simpa only [State.spAligned, sp] using aligned) (enc.trans inputPtr) tab
    · intro a own
      by_cases hit : items.Contains a
      · have marked : paint a = true := by simp [paint, hit]
        have perm := tablePerm a hit
        have lazy := eagerOn_marked paint inside.mem marked
        simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, initPerm, perm, lazy]
      · exact eagerOn_preserves_read paint (initRead a (readable a own hit))
    · intro a own
      have permit := writable a own
      rw [Crypto.ARM64.Imported.locality_mem_setMem, eagerOn_canWrite]
      simpa only [Memory.canWrite, Memory.allPerm, initPerm] using permit
  have initialized (a : BitVec 64)
      (read : Rlp.ARM64.decodeRead (.decode encoded items off bytes) a) : inside.mem.canRead a 1 = true := by
    rcases read with (header | payload) | descriptor
    · apply initRead a
      apply inputRead a
      change encoded.base.toNat ≤ a.toNat ∧ a.toNat < encoded.base.toNat + 24 at header
      change encoded.base.toNat ≤ a.toNat ∧ a.toNat < encoded.base.toNat + encoded.bytes
      have lower := input.lower
      have fit := input.fits
      omega
    · apply initRead a
      apply inputRead a
      have valid := input.sized.1
      obtain ⟨_, subset⟩ := Rlp.Layout.subregion valid (show off + 1 * bytes.size ≤ encoded.bytes by
        simpa using input.fits) (show 0 < 1 * bytes.size by simpa using admitted.1)
      exact subset a payload
    · change items.base.toNat ≤ a.toNat ∧ a.toNat < items.base.toNat + 8 at descriptor
      let i := a.toNat - items.base.toNat
      have fit : i < 8 := by unfold i; omega
      have finite : i < 2^64 := by omega
      have sum : items.base.toNat + i < 2^64 := by have h := a.isLt; unfold i; omega
      have same : a = items.base + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add_of_lt (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite] using sum),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
        unfold i
        omega
      have inTable : items.Contains a := by
        change items.base.toNat ≤ a.toNat ∧ a.toNat < items.base.toNat + items.bytes
        rw [capacity]
        change _ ∧ a.toNat < items.base.toNat + 9624
        omega
      have readable := tablePerm a inTable
      have fresh : inside.mem.isLazyFree a = false := by
        rw [mem, same]
        exact writeSized_eagerWritten _ .X64 _ _ _ fit
      simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, initPerm, readable, fresh]
  obtain ⟨out, native, replayed, returned, result, frame, reads, published⟩ :=
    entry.replayDecode paint admitted capacity outsidePaint initialized
  have path := Image.appendSteps steps (native _ (Image.noHooks base · target) rfl)
  refine ⟨inside, out, path, mem, sp, ?_, atInput.trans inputPtr, atScratch, atOut, returned, result,
    fun a => (decodePath_perm replayed a).trans (initPerm a), frame, reads, published⟩
  rw [wire, inputPtr]
  congr 1
  exact Rlp.Layout.read_word_at input.offsetWord

end Discv5.ENRDecode.ARM64
