import ImportedProofs.Secp256k1Decompress.ARM64.PublishPath

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents decodedEvents_length savedRegister writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Secp256k1LiftX (ProjectivePoint liftX)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Entry.publicationAccess {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (sp : t.sp = s.sp - 256#64)
    (dest : t.readReg64 .x20 = s.readReg64 .x1) : PublicationAccess t := by
  have frameBase : (stack s).base = s.sp - 704#64 := rfl
  have source (off : Nat) (fits : off + 8 ≤ 704) :
      t.mem.canRead ((stack s).base + BitVec.ofNat 64 off) 8 = true :=
    serial_readable run _ _ (caller_region_read _ _ h.stackGrant.toReadable.valid
      h.stackGrant.toReadable.bytes off 8 fits)
  have target (off : Nat) (fits : off + 8 ≤ 64) :
      t.mem.canWrite ((output s).base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ h.outputGrant.toReadable.valid (fun p hp => by
      have perm := run.keeps_permissions p
      simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, ← perm] using
        h.outputGrant.writes p hp) off 8 fits
  have xptr : t.sp + 96#64 = (stack s).base + 544#64 := by
    rw [sp, frameBase]
    bv_omega
  have yptr : t.sp + 128#64 = (stack s).base + 576#64 := by
    rw [sp, frameBase]
    bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xptr]
    constructor
    · exact source 544 (by decide)
    · rw [BitVec.add_assoc]; exact source 552 (by decide)
    · rw [BitVec.add_assoc]; exact source 560 (by decide)
    · rw [BitVec.add_assoc]; exact source 568 (by decide)
  · rw [yptr]
    constructor
    · exact source 576 (by decide)
    · rw [BitVec.add_assoc]; exact source 584 (by decide)
    · rw [BitVec.add_assoc]; exact source 592 (by decide)
    · rw [BitVec.add_assoc]; exact source 600 (by decide)
  · rw [dest]
    change Crypto.P256.ModAdd.ARM64.WriteBlock t.mem (output s).base
    constructor
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using target 0 (by decide)
    · exact target 8 (by decide)
    · exact target 16 (by decide)
    · exact target 24 (by decide)
  · rw [dest]
    change Crypto.P256.ModAdd.ARM64.WriteBlock t.mem ((output s).base + 32#64)
    constructor
    · exact target 32 (by decide)
    · rw [BitVec.add_assoc]; exact target 40 (by decide)
    · rw [BitVec.add_assoc]; exact target 48 (by decide)
    · rw [BitVec.add_assoc]; exact target 56 (by decide)

private theorem writeLimbs_frame (m : Arm64.Memory) (r : Region) (v : Words) (p : Word)
    (size : r.bytes = 32) (valid : r.Valid) (outside : ¬ r.Contains p) :
    (writeLimbs m r.base v).cells p = m.cells p := by
  have far := caller_outside_delta r valid p outside
  rw [size] at far
  exact writeWords_outside _ _ _ _ _ far

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Entry.publicationPoint {s t : State} {point : ProjectivePoint} (h : Entry s)
    (sp : t.sp = s.sp - 256#64) (dest : t.readReg64 .x20 = s.readReg64 .x1)
    (x : (readLimbs t.mem (t.sp + 96#64)).value = point.x)
    (y : (readLimbs t.mem (t.sp + 128#64)).value = point.y)
    (access : PublicationAccess t) :
    (∀ i : Fin 32, (runDecoded publish t).mem.read8 ((output s).base + BitVec.ofNat 64 i.val) =
        BitVec.ofNat 8 (point.x >>> (8 * (31 - i.val)))) ∧
      (∀ i : Fin 32, (runDecoded publish t).mem.read8 ((output s).base + 32#64 + BitVec.ofNat 64 i.val) =
        BitVec.ofNat 8 (point.y >>> (8 * (31 - i.val)))) ∧
      (∀ p, ¬ (output s).Contains p → (runDecoded publish t).mem.cells p = t.mem.cells p) := by
  have dst : t.readReg64 .x20 = (output s).base := dest
  let low := regionSlice (output s) 0 32
  let high := regionSlice (output s) 32 32
  have lowBase : low.base = (output s).base := BitVec.add_zero _
  have highBase : high.base = (output s).base + 32#64 := rfl
  have lowValid : low.Valid := regionSlice_valid _ 0 32 h.outputGrant.toReadable.valid
    (by change 0 + 32 ≤ 64; decide)
  have highValid : high.Valid := regionSlice_valid _ 32 32 h.outputGrant.toReadable.valid
    (by change 32 + 32 ≤ 64; decide)
  have field := publication t access
  let valueX := readLimbs t.mem (t.sp + 96#64)
  let lx := writeLimbs t.mem low.base (reversed valueX)
  have savedY p (inside : (stack s).Contains p) : lx.cells p = t.mem.cells p :=
    writeLimbs_frame _ low _ p rfl lowValid (fun hit =>
      h.stackOutput p ⟨inside, regionSlice_inside _ 0 32 h.outputGrant.toReadable.valid
        (by change 0 + 32 ≤ 64; decide) p hit⟩)
  have sourceY : t.sp + 128#64 = (stack s).base + 576#64 := by
    rw [sp]
    change s.sp - 256#64 + 128#64 = s.sp - 704#64 + 576#64
    bv_omega
  have sameY := read_limbs_on h.stackGrant.toReadable.valid savedY 576
    (by change 576 + 32 ≤ 704; decide)
  have dataY : readLimbs lx (t.sp + 128#64) = readLimbs t.mem (t.sp + 128#64) := by
    rw [sourceY]
    exact sameY
  let valueY := readLimbs t.mem (t.sp + 128#64)
  have memory : (runDecoded publish t).mem = writeLimbs lx high.base (reversed valueY) := by
    rw [field.memory, dst]
    change writeLimbs (writeLimbs t.mem (output s).base (reversed valueX)) high.base
      (reversed (readLimbs (writeLimbs t.mem (output s).base (reversed valueX))
        (t.sp + 128#64))) = _
    rw [← lowBase, dataY]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [memory, ← lowBase]
    have inside : low.Contains (low.base + BitVec.ofNat 64 i.val) :=
      caller_region_contains_offset _ lowValid _ i.isLt
    have separate := regionSlices_disjoint _ 0 32 32 32 h.outputGrant.toReadable.valid
      (by decide) (by change 32 + 32 ≤ 64; decide)
    rw [read8_of_cell _ (writeLimbs_frame _ high _ _ rfl highValid (fun hit => separate _ ⟨inside, hit⟩))]
    rw [written_coordinate_byte, show valueX.value = point.x from x]
  · intro i
    rw [memory, ← highBase, written_coordinate_byte, show valueY.value = point.y from y]
  · intro p outside
    rw [memory]
    have highOutside : ¬ high.Contains p := fun hit => outside (regionSlice_inside _ 32 32
      h.outputGrant.toReadable.valid (by change 32 + 32 ≤ 64; decide) p hit)
    have lowOutside : ¬ low.Contains p := fun hit => outside (regionSlice_inside _ 0 32
      h.outputGrant.toReadable.valid (by change 0 + 32 ≤ 64; decide) p hit)
    exact (writeLimbs_frame _ high _ p rfl highValid highOutside).trans
      (writeLimbs_frame _ low _ p rfl lowValid lowOutside)

def hasAcceptedTrace (s out : State) (trace : List InstructionObservation) : Prop :=
  ∃ before frontTrace,
    hasAffineTrace s before frontTrace ∧
    trace = (frontTrace ++ decodedEvents publish before) ++ decodedEvents leave (runDecoded publish before) ∧
    before.status = .Running ∧ before.pc = s.pc + 0x44#64 ∧ before.sp = s.sp - 256#64 ∧
    before.readReg64 .x20 = s.readReg64 .x1 ∧ PublicationAccess before ∧
    ExitAccess (runDecoded publish before) ∧ out = runDecoded leave (runDecoded publish before)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem Entry.accept {s : State} {point : ProjectivePoint} (h : Entry s)
    (accepted : liftX (inputTag s) (inputX s) = some point)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ hasAcceptedTrace s out events ∧
      events.length ≤ 236715 ∧
      out.status = .Running ∧ out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧
      out.readReg64 .x0 = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ i : Fin 32, out.mem.read8 ((output s).base + BitVec.ofNat 64 i.val) =
        BitVec.ofNat 8 (point.x >>> (8 * (31 - i.val)))) ∧
      (∀ i : Fin 32, out.mem.read8 ((output s).base + 32#64 + BitVec.ofNat 64 i.val) =
        BitVec.ofNat 8 (point.y >>> (8 * (31 - i.val)))) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, t, run, traced, cost, live, sp, pc, dst, xyX, xyY, saved, frame⟩ :=
    h.replay_accepted accepted inverseExponent
  have access := h.publicationAccess run sp dst
  have publishRun := publication_replay pc (run.keeps_code (h.code .decompress)) live access
  let u := runDecoded publish t
  have effect := publication t access
  obtain ⟨bytesX, bytesY, writes⟩ := h.publicationPoint sp dst xyX xyY access
  have publishedSP : u.sp = s.sp - 256#64 := effect.stack.trans sp
  have publishedLive : u.status = .Running := effect.live.trans live
  have publishedPC : u.pc = s.pc + 0x94#64 := by
    rw [show u.pc = t.pc + 80#64 from effect.pc, pc, BitVec.add_assoc]
    rfl
  have saves p (hp : (spilled s).Contains p) : u.mem.cells p = (frameMem s 96#64).cells p :=
    (writes p (fun hit => h.stackOutput p ⟨h.spillInside p hp, hit⟩)).trans (saved p hp)
  obtain ⟨exitAccess, registers⟩ := h.restoreSpills publishedSP saves
  have exit := exit_effect u exitAccess
  have tail := exit_step publishedPC ((run.append publishRun).keeps_code (h.code .decompress))
    publishedLive exitAccess
  have bound : ((events ++ decodedEvents publish t) ++ decodedEvents leave u).length ≤ 236715 := by
    rw [List.length_append, List.length_append, decodedEvents_length, decodedEvents_length]
    change events.length + 20 + 8 ≤ 236715
    omega
  refine ⟨_, _, (run.append publishRun).append tail,
    ⟨t, events, traced, rfl, live, pc, sp, dst, access, exitAccess, rfl⟩, bound, exit.live.trans publishedLive, ?_, ?_,
    exit.status.trans effect.returnedStatus, fun i => (exit.saved i).trans (registers i), ?_, ?_, ?_⟩
  · rw [exit.stack, publishedSP, BitVec.sub_add_cancel]
  · exact exit.pc.trans (by simpa only [BitVec.add_assoc] using registers 1)
  · intro i
    rw [exit.memory]
    exact bytesX i
  · intro i
    rw [exit.memory]
    exact bytesY i
  · intro p outsideStack outsideOutput
    rw [exit.memory]
    exact (writes p outsideOutput).trans (frame p outsideStack)

end Discv5.Imported.Secp256k1Decompress.ARM64
