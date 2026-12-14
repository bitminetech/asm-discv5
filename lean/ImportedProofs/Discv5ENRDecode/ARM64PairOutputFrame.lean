import ImportedProofs.Discv5ENRDecode.ARM64CanonicalPairScan
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationFrames

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (writeBytes_outside)
open Discv5.ENREndpoint.ARM64 (write32_bytes word32Bytes slice_inside)

set_option maxRecDepth 14000

private theorem writeSlotWord_keeps (m : Memory) (p a : BitVec 64) (off : Nat) (w : BitVec 32)
    (fit : off + 4 ≤ 20) (away : ¬ Within p 20 a) :
    (m.write32 (p + BitVec.ofNat 64 off) w).cells a = m.cells a := by
  rw [write32_bytes]
  apply writeBytes_outside
  intro hit
  exact away (slice_inside fit hit)

theorem pairSlotMemory_keeps {base : BitVec 64} {s : State} {a : BitVec 64}
    (away : ¬ Within (s.readReg64 .x17) 20 a) :
    (pairSlotMemory base s).cells a = s.mem.cells a := by
  simp only [pairSlotMemory, pairWritePrefix, State.setPC, State.setMem]
  simp only [show (12 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
    show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  rw [writeSlotWord_keeps _ _ _ 12 _ (by decide) away,
    writeSlotWord_keeps _ _ _ 8 _ (by decide) away, writeSlotWord_keeps _ _ _ 16 _ (by decide) away,
    writeSlotWord_keeps _ _ _ 4 _ (by decide) away]
  have first := writeSlotWord_keeps s.mem (s.readReg64 .x17) a 0
    ((s.readReg64 .x14 - s.readReg64 .x22).truncate 32) (by decide) away
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first

theorem pairContinuedMemory_keepsExact {base : BitVec 64} {s : State} {a : BitVec 64}
    (slot : ¬ Within (s.readReg64 .x17) 20 a)
    (fields : ¬ FieldWrites (s.readReg64 .x21) a) :
    (pairContinuedMemory base s).cells a = s.mem.cells a := by
  unfold pairContinuedMemory
  split
  · have field := stringFieldWriteFrame (pairDispatchState base s)
    change FieldWriteFrame (s.readReg64 .x21) (pairSlotMemory base s)
      (stringFieldMemory (pairDispatchState base s)) at field
    exact (field.1 a fields).trans (pairSlotMemory_keeps slot)
  · exact pairSlotMemory_keeps slot

theorem pairAdvanceOutput_keeps {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (advanced : PairCursorAdvanced base s prepared t) (a : BitVec 64) (inOutput : out.Contains a)
    (slot : ¬ Within (out.base + BitVec.ofNat 64 (pairSlotOffset s)) 20 a)
    (fields : ¬ FieldWrites out.base a) :
    t.mem.cells a = s.mem.cells a := by
  obtain ⟨_, _, _, setup, result, _⟩ := advanced
  have pos : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have origin : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  rw [result.memory, pairContinuedMemory_keepsExact (pos.symm ▸ slot) (origin.symm ▸ fields),
    setup.memory, inv.sp]
  exact writeWord_outside _ _ _ (fun j hi h => loan.stackApart _ ⟨j, by omega, h⟩ inOutput)

theorem PairScanResult.keepsOutputByte {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (auth : t.pc = base + 0x3c8) (a : BitVec 64) (inOutput : out.Contains a)
    (fields : ¬ FieldWrites out.base a)
    (slots : ∀ j < n, ¬ Within (out.base + BitVec.ofNat 64 (136 + 24 * ((s.readReg64 .x27).toNat + j))) 20 a) :
    t.mem.cells a = s.mem.cells a := by
  induction run with
  | @stop start result _ iteration _ =>
    have offNe (x : BitVec 64) (different : (0x3c8 : BitVec 64) ≠ x) (pc : result.pc = base + x) : False :=
      different ((BitVec.add_right_inj base).mp (auth.symm.trans pc))
    cases iteration with
    | exhausted _ _ gate => rw [gate]; rfl
    | keyRejected _ _ _ pc => exact (offNe _ (by decide) pc).elim
    | valueMissing _ _ _ _ pc => exact (offNe _ (by decide) pc).elim
    | valueProcessed prepared _ _ _ _ _ effect =>
      by_cases rejected : pairContinuedRejected base prepared
      · exact (offNe 0x494 (by decide) (by simpa only [if_pos rejected] using effect.pc)).elim
      · exact (offNe 0x12c (by decide) (by simpa only [if_neg rejected] using effect.pc)).elim
  | @next start prepared middle final k inv advanced tail ih =>
    have present := advanced.2.2.1
    have setup := advanced.2.2.2.1
    have continued := advanced.2.2.2.2.1
    have accepted := advanced.2.2.2.2.2
    have count : (middle.readReg64 .x27).toNat = (start.readReg64 .x27).toNat + 1 := by
      rw [continued.count accepted, setup.regs 27#5 (by decide) (by decide), BitVec.toNat_add]
      change ((start.readReg64 .x27).toNat + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt present.1) (by decide))
    have first := pairAdvanceOutput_keeps loan inv advanced a inOutput
      (by simpa only [pairSlotOffset, Nat.add_zero] using slots 0 (by omega)) fields
    refine (ih auth ?_).trans first
    intro j small
    rw [count, Nat.add_assoc, Nat.add_comm 1 j]
    exact slots (j + 1) (by omega)

end Discv5.ENRDecode.ARM64
