import Proofs.Discv5SendPacketRISCV64EndpointCopy

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement patchWord word_regs)

set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

def packetTrace (p : Placement) (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [event base 30 (lengthAddress p s), event base 31, event base 32, event base 33, event base 34]

private theorem put_mem (s : Machine) (r : Register) (v : RegisterType r) :
    (put s r v).mem = s.mem := rfl

theorem prepare_packet_copy {p : Placement} {s child t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (regs : CopyRegisters p s child) (saved : stackCells p s child)
    (copied : CopyResult p s child t (targetRegion s) (destinationEndpoint p s) (endpointResume base)) :
    ∃ u, BodyReplay base (link s) t (packetTrace p s base) u ∧
      CopyReady p s u base (recordLoan p s) (destinationData p s) (copyResume base) ∧
      stackCells p s u ∧ u.mem = (patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem := by
  have cursor : LiveCursor p s base 30 t :=
    ⟨copied.frame, copied.pc, copied.sp, copied.stack entry fits (endpoint_loans entry fits) saved⟩
  have cache := (copied.kept.protectedRegisters .x18 rfl).trans regs.cache
  have savedSize := (copied.kept.protectedRegisters .x19 rfl).trans regs.size
  have reserve := (copied.kept.protectedRegisters .x20 rfl).trans regs.reserve
  let a := storedLength p s t base
  obtain ⟨stored, c31⟩ := record_length_store entry fits cursor reserve savedSize
  have ready : Gpr.read (prepared base 31 a) .x20 = some (outputRegion p s).base := by
    simp (config := {decide := true}) only [a, storedLength, prepared, Gpr.read, read_put_other, word_regs, reserve]
  let b := writeAdvance base 31 a .x10 ((outputRegion p s).base + (56 : BitVec 12).signExtend 64) (sitePC base 32)
  obtain ⟨ptr, c32⟩ := c31.addAt (j := 32) entry .x10 .x20 _ 56 ready rfl rfl
  have sourceReg : Gpr.read (prepared base 32 b) .x18 = some (byteList s) := by
    simp (config := {decide := true}) only [b, a, storedLength, prepared, writeAdvance, Gpr.read,
      Gpr.write, read_put_other, word_regs, cache]
  let c := writeAdvance base 32 b .x11 ((recordLoan p s).base) (sitePC base 33)
  obtain ⟨start, c33⟩ := c32.addAt (j := 33) entry .x11 .x18 _ 24 sourceReg rfl rfl
  have lentSize : Gpr.read (prepared base 33 c) .x19 = some (cacheLengthWord p s) := by
    simp (config := {decide := true}) only [c, b, a, storedLength, prepared, writeAdvance, Gpr.read,
      Gpr.write, read_put_other, word_regs, savedSize]
  let d := writeAdvance base 33 c .x12 (0#64 + cacheLengthWord p s) (sitePC base 34)
  obtain ⟨size, c34⟩ := c33.sumAt (j := 34) entry .x12 .zero .x19 0 _ rfl lentSize rfl rfl
  obtain ⟨jal, frameAfter, pc, ra⟩ := copy_jump entry c34.frame c34.pc
  let u := entered d (copyPC base) (copyResume base)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simpa only [packetTrace, List.append_assoc, List.singleton_append] using
      ((((stored.append ptr).append start).append size).append jal)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact frameAfter
    · exact pc
    · have before : d.regs.get? .x2 = some (stack s).base := c34.stack
      unfold u entered
      simpa (config := {decide := true}) only [read_put_other] using before
    · exact ra
    · simp (config := {decide := true}) only [u, d, c, b, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
      rfl
    · simp (config := {decide := true}) only [u, d, c, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
    · simp (config := {decide := true}) only [u, d, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put, BitVec.zero_add]
      change some (cacheLengthWord p s) = some (BitVec.ofNat 64 (cacheLengthWord p s).toNat)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro address owns
    change u.mem[(p.physical address).toNat]? = _
    rw [show u.mem = d.mem by simp only [u, entered, put_mem]]
    exact c34.memory address owns
  · simp only [u, d, c, b, a, entered, writeAdvance, prepared, Gpr.write, storedLength, put_mem]
    rfl

end Discv5.SendPacket.RISCV64
