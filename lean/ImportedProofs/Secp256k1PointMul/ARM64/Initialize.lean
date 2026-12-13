import ImportedProofs.Secp256k1PointMul.ARM64.Entry

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Secp256k1PointDouble (FieldElement montgomeryDecode montgomeryPoint prime radixInverse)

theorem one_decodes : montgomeryDecode 0x1000003d1 = 1 := by
  let radix := Crypto.P256.ModMul.radix
  have residue : (0x1000003d1 : Nat) = radix % prime := by decide +kernel
  have coprime : radix.gcd prime = 1 := by decide +kernel
  have bezout := Nat.gcd_eq_gcd_ab radix prime
  rw [coprime] at bezout
  have eq := congrArg (fun x : Int => (x : FieldElement)) bezout
  rw [residue, montgomeryDecode, ZMod.natCast_mod]
  simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, radixInverse, radix] using eq.symm

theorem infinity_representation : montgomeryPoint 0 0x1000003d1 0 = infinity := by
  simp [montgomeryPoint, one_decodes, infinity, show montgomeryDecode 0 = 0 by simp [montgomeryDecode]]

def infinityCode : List Arm64.Instr :=
  [.stp .W64 .xzr .xzr (.Offset .sp 0),
   .stp .W64 .xzr .xzr (.Offset .sp 16)] ++
  Secp256k1PointAdd.ARM64.copy32 .x28 .sp 40 32 ++
  [.stp .W64 .xzr .xzr (.Offset .sp 64), .stp .W64 .xzr .xzr (.Offset .sp 80),
   .moveWide .W64 .MOVZ .x21 255 0]

theorem infinity_checked : checkStraightLine program 116 infinityCode = true := by decide +kernel

def infinityMemory (s : Arm64.State) : Arm64.Memory :=
  let clearX := writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩
  let setY := writeLimbs clearX (s.sp + 32) (readLimbs s.mem (s.readReg64 .x28 + 40))
  writeLimbs setY (s.sp + 64) ⟨0, 0, 0, 0⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
set_option linter.unusedSimpArgs false in
theorem infinity_effect (s : Arm64.State)
    (aligned : s.sp &&& 15#64 = 0#64)
    (read : ReadBlock s.mem (s.readReg64 .x28 + 40))
    (w0 : WriteBlock s.mem s.sp)
    (w1 : WriteBlock s.mem (s.sp + 32))
    (w2 : WriteBlock s.mem (s.sp + 64))
    (keepOne : ∀ i : Fin 4,
      (writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩).read64
        (s.readReg64 .x28 + 40 + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (s.readReg64 .x28 + 40 + BitVec.ofNat 64 (8 * i.val))) :
    let t := runDecoded infinityCode s
    t.mem = infinityMemory s ∧ t.pc = s.pc + 44 ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 .x21 = 255 := by
  obtain ⟨r0, r1, r2, r3⟩ := read
  obtain ⟨w00, w01, w02, w03⟩ := w0
  obtain ⟨w10, w11, w12, w13⟩ := w1
  obtain ⟨w20, w21, w22, w23⟩ := w2
  have k0 := keepOne 0
  have k1 := keepOne 1
  have k2 := keepOne 2
  have k3 := keepOne 3
  have rr0 : (writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩).canRead _ _ = true := Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r0
  have rr1 : (writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩).canRead _ _ = true := Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r1
  have rr2 : (writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩).canRead _ _ = true := Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r2
  have rr3 : (writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩).canRead _ _ = true := Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.RegFile.read, Arm64.Reg.x28, readLimbs, writeLimbs, writeWords, wordAt, BitVec.add_assoc] at r0 r1 r2 r3 w00 w01 w02 w03 w10 w11 w12 w13 w20 w21 w22 w23 k0 k1 k2 k3 rr0 rr1 rr2 rr3
  simp (config := {decide := true}) [infinityCode, Secp256k1PointAdd.ARM64.copy32,
    infinityMemory, address, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execLdp, Arm64.execStp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x14, Arm64.Reg.x21, Arm64.Reg.x28, Arm64.Reg.xzr, readLimbs, writeLimbs, writeWords,
    wordAt, BitVec.truncate_eq_setWidth, BitVec.add_assoc, addWithCarry64_add,
    aligned, r0, r1, r2, r3, w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23,
    k0, k1, k2, k3, rr0, rr1, rr2, rr3]

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)
open Secp256k1PointAdd.ARM64 (read_block write_block read_limbs_eq)

private theorem accumulator_at {base : Word} {inv : Invocation base} {s : Arm64.State}
    (active : Active inv s) : (localRegion inv.cpu .accumulator).base = s.sp := by
  rw [local_base, active.stackAt]
  simp [coreSP, Local.offset]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem memory_preserves_one {base : Word} {inv : Invocation base} {s : Arm64.State}
    (entry : EntryState inv s (base + 116#64)) (i : Fin 4) :
    (writeLimbs s.mem s.sp ⟨0, 0, 0, 0⟩).read64
      (s.readReg64 .x28 + 40 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.readReg64 .x28 + 40 + BitVec.ofNat 64 (8 * i.val)) := by
  rw [entry.modAt, ← accumulator_at entry.active]
  let r := localRegion inv.cpu .accumulator
  have vr := regionSlice_valid r 0 32 (local_valid inv.stackValid _) (by change 32 ≤ 96; decide)
  have atR : (regionSlice r 0 32).base = r.base := by simp [regionSlice]
  apply read64_eq_of_cells
  intro j
  change (writeLimbs s.mem r.base ⟨0, 0, 0, 0⟩).cells _ = s.mem.cells _
  rw [← atR]
  apply cells_preserved _ (regionSlice r 0 32) _ _ (by rfl) vr
  intro regionHit
  have constantHit : (modulus base).Contains
      ((modulus base).base + 40 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    change (modulus base).Contains ((modulus base).base +
      (BitVec.ofNat 64 40 + BitVec.ofNat 64 (8 * i.val + j.val)))
    rw [← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.modulusValid _ (by
      have := i.isLt
      have := j.isLt
      change 40 + (8 * i.val + j.val) < 72
      omega)
  exact inv.stackModulus _ ⟨local_inside inv.stackValid _ _ (regionSlice_inside _ _ _ (local_valid inv.stackValid _)
    (by change 32 ≤ 96; decide) _ regionHit), constantHit⟩

structure InfinityState {base : Word} (inv : Invocation base) (s : Arm64.State) : Prop where
  entry : EntryState inv s (base + 160#64)
  counter : s.readReg64 .x21 = 255
  reduced : Reduced s.mem (localRegion inv.cpu .accumulator).base
  point : pointAt s.mem (localRegion inv.cpu .accumulator).base = infinity

private theorem initialize_registers :
    infinityCode.all (Crypto.AES128CTR.ARM64.preservesRegisters
      (fun r => r == 2 || r == 18 || r == 19 || r == 20 || r == 28)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem initialize_accumulator {base : Word} (inv : Invocation base) {s : Arm64.State}
    (entry : EntryState inv s (base + 116#64)) :
    let t := runDecoded infinityCode s
    LinkedExecution (images base) s (decodedEvents infinityCode s) t ∧
      InfinityState inv t ∧
      (∀ p, ¬(localRegion inv.cpu .accumulator).Contains p → t.mem.cells p = s.mem.cells p) := by
  let r := localRegion inv.cpu .accumulator
  have valid := local_valid inv.stackValid .accumulator
  have stackAt : r.base = s.sp := accumulator_at entry.active
  have w (off : Nat) (fits : off + 32 ≤ 96) : WriteBlock s.mem (r.base + BitVec.ofNat 64 off) :=
    write_block valid (entry.active.write (fun p hp => inv.stackWrite p (local_inside inv.stackValid _ _ hp))) _ fits
  have w0 : WriteBlock s.mem s.sp := by simpa only [stackAt, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using w 0 (by decide)
  have w1 : WriteBlock s.mem (s.sp + 32) := by simpa only [stackAt] using w 32 (by decide)
  have w2 : WriteBlock s.mem (s.sp + 64) := by simpa only [stackAt] using w 64 (by decide)
  have rd : ReadBlock s.mem (s.readReg64 .x28 + 40) := by
    rw [entry.modAt]
    exact read_block inv.modulusValid (entry.active.read inv.modulusRead) _ (by change 40 + 32 ≤ 72; decide)
  obtain ⟨mem, pc, status, sp, counter⟩ :=
    infinity_effect s (beq_iff_eq.mp entry.active.aligned) rd w0 w1 w2 (memory_preserves_one entry)
  let t := runDecoded infinityCode s
  let words := readLimbs s.mem (s.readReg64 .x28 + 40)
  let b (off : Nat) := regionSlice r off 32
  let x := writeLimbs s.mem (b 0).base ⟨0, 0, 0, 0⟩
  let y := writeLimbs x (b 32).base words
  let z := writeLimbs y (b 64).base ⟨0, 0, 0, 0⟩
  have memory : t.mem = z := by
    rw [mem]
    simp only [z, y, x, b, infinityMemory, regionSlice, stackAt, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rfl
  have v (off : Nat) (fits : off + 32 ≤ 96) : (b off).Valid := regionSlice_valid _ _ _ valid fits
  have inside (off : Nat) (fits : off + 32 ≤ 96) (p : Word) :
      (b off).Contains p → r.Contains p := regionSlice_inside _ _ _ valid fits p
  have fx (p : Word) (away : ¬(b 0).Contains p) : x.cells p = s.mem.cells p :=
    cells_preserved _ _ _ _ (by rfl) (v 0 (by decide)) away
  have fy (p : Word) (away : ¬(b 32).Contains p) : y.cells p = x.cells p :=
    cells_preserved _ _ _ _ (by rfl) (v 32 (by decide)) away
  have fz (p : Word) (away : ¬(b 64).Contains p) : z.cells p = y.cells p :=
    cells_preserved _ _ _ _ (by rfl) (v 64 (by decide)) away
  have frame (p : Word) (away : ¬r.Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [memory]
    exact (fz p (fun h => away (inside 64 (by decide) p h))).trans
      ((fy p (fun h => away (inside 32 (by decide) p h))).trans
       (fx p (fun h => away (inside 0 (by decide) p h))))
  have apart (a c : Nat) (order : a + 32 ≤ c) (fits : c + 32 ≤ 96) : (b a).Disjoint (b c) :=
    regionSlices_disjoint _ _ _ _ _ valid order fits
  have keep {m n : Arm64.Memory} (off : Nat) (fits : off + 32 ≤ 96)
      (cells : ∀ (p : Word), (b off).Contains p → m.cells p = n.cells p) :
      readLimbs m (b off).base = readLimbs n (b off).base := by
    have eq := read_limbs_eq (b off) (v off fits) 0 (by change 0 + 32 ≤ 32; decide) cells
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using eq
  have hx : readLimbs z r.base = ⟨0, 0, 0, 0⟩ := by
    have zeroAt : (b 0).base = r.base := by simp [b, regionSlice]
    rw [← zeroAt]
    exact (keep 0 (by decide) (fun p hp => fz p (fun hc => apart 0 64 (by decide) (by decide) p ⟨hp, hc⟩))).trans
      ((keep 0 (by decide) (fun p hp => fy p (fun hc => apart 0 32 (by decide) (by decide) p ⟨hp, hc⟩))).trans
        (limbs_written _ _ _))
  have hy : readLimbs z (r.base + 32) = words :=
    (keep 32 (by decide) (fun p hp => fz p (fun hc => apart 32 64 (by decide) (by decide) p ⟨hp, hc⟩))).trans
      (limbs_written _ _ _)
  have hz : readLimbs z (r.base + 64) = ⟨0, 0, 0, 0⟩ := limbs_written _ _ _
  have one : words.value = 0x1000003d1 := by
    change ValueAt s.mem (s.readReg64 .x28 + 40) = _
    rw [entry.modAt]
    exact (value_equal (m := s.mem) (n := inv.cpu.mem) inv.modulusValid 40 (by change 40 + 32 ≤ 72; decide)
      (fun p hp => entry.active.readonly p (fun hs => inv.stackModulus p ⟨hs, hp⟩))).trans inv.oneValue
  have valueX : ValueAt t.mem r.base = 0 := by
    change (readLimbs t.mem r.base).value = _
    rw [memory, hx]
    rfl
  have valueY : ValueAt t.mem (r.base + 32) = 0x1000003d1 := by
    change (readLimbs t.mem (r.base + 32)).value = _
    rw [memory, hy]
    exact one
  have valueZ : ValueAt t.mem (r.base + 64) = 0 := by
    change (readLimbs t.mem (r.base + 64)).value = _
    rw [memory, hz]
    rfl
  have live := status.trans entry.active.live
  have path := wrapper_fragment infinity_checked entry.pcAt entry.active.loaded live
  have regs := Crypto.AES128CTR.ARM64.decoded_register_frame _ infinityCode s initialize_registers
  refine ⟨path, ⟨⟨entry.active.advance path live sp (fun p hp => frame p (fun h =>
    hp (local_inside inv.stackValid _ p h))), ?_, (regs.regs 2 rfl).trans entry.srcAt,
    (regs.regs 19 rfl).trans entry.outAt, (regs.regs 20 rfl).trans entry.scalarAt,
    (regs.regs 28 rfl).trans entry.modAt, (regs.regs 18 rfl).trans entry.platform, ?_⟩,
    counter, ⟨?_, ?_, ?_⟩, ?_⟩, frame⟩
  · change t.pc = _
    rw [pc, entry.pcAt, BitVec.add_assoc]
    rfl
  · intro p hp
    have disjoint : r.Disjoint (spill inv.cpu) :=
      regionSlices_disjoint (stack inv.cpu) 544 96 832 96 inv.stackValid (by decide)
        (by change 832 + 96 ≤ 928; decide)
    exact (frame p (fun hr => disjoint p ⟨hr, hp⟩)).trans (entry.spilled p hp)
  · change ValueAt t.mem r.base < prime
    rw [valueX]
    decide +kernel
  · change ValueAt t.mem (r.base + 32) < prime
    rw [valueY]
    decide +kernel
  · change ValueAt t.mem (r.base + 64) < prime
    rw [valueZ]
    decide +kernel
  · change montgomeryPoint (ValueAt t.mem r.base) (ValueAt t.mem (r.base + 32)) (ValueAt t.mem (r.base + 64)) = _
    rw [valueX, valueY, valueZ, infinity_representation]

end Discv5.Imported.Secp256k1PointMul.ARM64
