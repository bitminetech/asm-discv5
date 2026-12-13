import ImportedProofs.Secp256k1LiftX.RISCV64.FieldStep

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (Readable Writable read_word_of_agreement read_limbs_of_agreement)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

structure WorkingState (initial now : CPU) (events : List (List Access)) (published : Bool := false) : Prop where
  replay : Replay (images initial.pc) initial events now
  stack : now.reg 2 = initial.reg 2 - 304#64
  output : now.reg 9 = initial.reg 10
  pool : now.reg 27 = initial.pc + 0x1068#64
  cells : ∀ p, ¬ (stackAt initial).Contains p → ¬ (outputAt initial).Contains p →
    now.mem.cells p = initial.mem.cells p
  beforePublication : published = false → ∀ p, ¬ (stackAt initial).Contains p →
    ¬ (FieldSlot.x.region initial).Contains p → now.mem.cells p = initial.mem.cells p
  saved : ∀ p, (saveArea initial).Contains p → now.mem.cells p = (tagged initial).mem.cells p

theorem WorkingState.read {s t : CPU} {events : List (List Access)} (w : WorkingState s t events)
    {r : Region} (rd : Readable s.mem r) : Readable t.mem r := by
  refine ⟨rd.extent, rd.aligned, fun p h => ?_⟩
  have read : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using rd.bytes p h
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using w.replay.keeps_access _ read

theorem WorkingState.write {s t : CPU} {events : List (List Access)} (w : WorkingState s t events)
    {r : Region} (wr : Writable s.mem r) : Writable t.mem r := by
  refine ⟨wr.extent, wr.aligned, fun p h => ?_⟩
  change t.mem.canWrite p 1 = true
  unfold Arm64.Memory.canWrite
  rw [allPerm_eq_of_perm w.replay.keeps_permissions]
  exact wr.bytes p h

theorem WorkingState.executable {s t : CPU} {events : List (List Access)} (w : WorkingState s t events)
    (c : EntryResources s) (r : Routine) :
    t.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true := by
  unfold Arm64.Memory.canExec
  rw [allPerm_eq_of_perm w.replay.keeps_permissions]
  exact c.executable r

theorem WorkingState.image_cells {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) (p : Addr) (hit : (imageAt s).Contains p) :
    t.mem.cells p = s.mem.cells p :=
  w.cells p (fun h => c.stackImage p ⟨h, hit⟩) (fun h => c.outputImage p ⟨h, hit⟩)

theorem WorkingState.image_limbs {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) (off : Nat)
    (fits : off + 32 ≤ (imageAt s).bytes) :
    (FieldSlot.image off).contents s t = (FieldSlot.image off).contents s s := by
  exact read_limbs_of_agreement _ _ _ (regionSlice_valid _ _ _ c.imageRead.extent fits) (by change 32 ≤ 32; decide)
    (fun p h => w.image_cells c p (regionSlice_inside _ _ _ c.imageRead.extent fits p h))

theorem WorkingState.image_word {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) (off : Nat)
    (fits : off + 8 ≤ (imageAt s).bytes) :
    t.mem.read64 (s.pc + BitVec.ofNat 64 off) = s.mem.read64 (s.pc + BitVec.ofNat 64 off) :=
  read_word_of_agreement _ _ _ c.imageRead.extent (w.image_cells c) off fits

theorem WorkingState.exec_grant {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) (r : Routine) :
    CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) t := by
  constructor
  · have even := c.ready.executable.align
    cases r <;> change (s.pc + BitVec.ofNat 64 _).toNat % 2 = 0 <;>
      simp only [Routine.offset, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · have available := w.executable c r
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (allPerm_true_iff _ _ _ _).mp available i (by
      change i < Crypto.Keccak256.byteLength ((images s.pc).bytes r) + 2
      omega)

theorem BodyStarted.working {s : CPU} (started : BodyStarted s) (c : EntryResources s) :
    WorkingState s (readyToEncode s) (startTrace s) := by
  refine ⟨started.trace, started.stack, started.out, started.modulus, ?_, ?_, ?_⟩
  · intro p stack _
    rw [started.memory]
    let r := FieldSlot.region s (.work 208)
    have valid : r.Valid := regionSlice_valid _ _ _ c.stackRead.extent (by change 240 ≤ 512; decide)
    have away : ¬ r.Contains p := fun hit =>
      stack (regionSlice_inside _ _ _ c.stackRead.extent (by change 240 ≤ 512; decide) p hit)
    rw [read_limbs_outside _ r valid rfl _ _ away]
    exact c.frame_cells p stack
  · intro _ p stack _
    rw [started.memory]
    let r := FieldSlot.region s (.work 208)
    have valid : r.Valid := regionSlice_valid _ _ _ c.stackRead.extent (by change 240 ≤ 512; decide)
    have away : ¬ r.Contains p := fun hit =>
      stack (regionSlice_inside _ _ _ c.stackRead.extent (by change 240 ≤ 512; decide) p hit)
    rw [read_limbs_outside _ r valid rfl _ _ away]
    exact c.frame_cells p stack
  · intro p save
    rw [started.memory]
    have valid := regionSlice_valid (stackAt s) 208 32 c.stackRead.extent (by change 240 ≤ 512; decide)
    apply read_limbs_outside _ (regionSlice (stackAt s) 208 32) valid rfl
    intro written
    exact regionSlices_disjoint _ 208 32 400 104 c.stackRead.extent (by decide)
      (by change 504 ≤ 512; decide) p ⟨written, save⟩

theorem WorkingState.run_field {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) (k : FieldSite)
    (pc : t.pc = s.pc + BitVec.ofNat 64 k.call.startOffset)
    (modulus : (readLimbs s.mem (multiplierConfig s).base).value = prime)
    (inverse : (s.mem.read64 ((multiplierConfig s).base + 32#64)).toNat = 0xd838091dd2253531)
    (lhs : (k.lhs.contents s t).value < prime) (rhs : (k.rhs.contents s t).value < prime) :
    FieldOutcome k s t := by
  have m : (readLimbs t.mem (multiplierConfig s).base).value = prime := by
    have same := w.image_limbs c 0x1068 (by change 0x1068 + 32 ≤ 0x11f8; decide)
    exact (congrArg Crypto.P256.ModAdd.Words.value same).trans modulus
  have n : (t.mem.read64 ((multiplierConfig s).base + 32#64)).toNat = 0xd838091dd2253531 := by
    have same := w.image_word c (0x1068 + 32) (by change 0x1068 + 32 + 8 ≤ 0x11f8; decide)
    rw [show (multiplierConfig s).base + 32#64 = s.pc + BitVec.ofNat 64 (0x1068 + 32) from by
      unfold multiplierConfig regionSlice imageAt; rw [BitVec.ofNat_add, BitVec.add_assoc]] at inverse ⊢
    rw [same, inverse]
  have xrd : Readable s.mem (FieldSlot.x.region s) := by
    have rd := Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice c.outputRead 0 32
      (by decide) (by change 32 ≤ 96; decide)
    simpa [FieldSlot.region, regionSlice, outputAt] using rd
  have xwr : Writable s.mem (FieldSlot.x.region s) := by
    have wr := Discv5.Imported.Secp256k1PointAffine.RISCV64.Writable.slice c.outputWrite 0 32
      (by decide) (by change 32 ≤ 96; decide)
    simpa [FieldSlot.region, regionSlice, outputAt] using wr
  exact (show FieldWorkspace k s t from
    ⟨pc, w.stack, w.output, w.pool, c.ready.executable.align, c.ready.after w.replay, w.exec_grant c _,
      w.read c.stackRead, w.write c.stackWrite, w.read xrd, w.write xwr, w.read c.imageRead,
      c.stackImage, c.stackOutput, c.outputRead.extent, m, n, lhs, rhs⟩).execute

private theorem field_dest_inside {s : CPU} (c : EntryResources s) (k : FieldSite) (p : Addr)
    (h : (k.result.region s).Contains p) : (stackAt s).Contains p ∨ (outputAt s).Contains p := by
  cases k
  · right
    have base : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by
      simp [FieldSlot.region, outputAt, regionSlice]
    change (FieldSlot.x.region s).Contains p at h
    rw [base] at h
    exact regionSlice_inside _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide) p h
  all_goals
    left
    exact regionSlice_inside _ _ _ c.stackRead.extent (by change _ ≤ 512; decide) p h

theorem WorkingState.after_field {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) {k : FieldSite} (out : FieldOutcome k s t) :
    WorkingState s (k.fieldAfter t) (events ++ k.call.fieldEvents k.op t) := by
  refine ⟨w.replay.append out.replay, out.stack.trans w.stack, out.out.trans w.output,
    out.pool.trans w.pool, ?_, ?_, ?_⟩
  · intro p noStack noOutput
    have scratch (hit : (multiplierScratch s).Contains p) : False :=
      noStack (regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 512; decide) p hit)
    have dest (hit : (k.result.region s).Contains p) : False :=
      (field_dest_inside c k p hit).elim noStack noOutput
    exact (out.cells p scratch dest).trans (w.cells p noStack noOutput)
  · intro _ p noStack noX
    have scratch (hit : (multiplierScratch s).Contains p) : False :=
      noStack (regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 512; decide) p hit)
    have dest (hit : (k.result.region s).Contains p) : False := by
      cases k
      · exact noX hit
      all_goals exact noStack (regionSlice_inside _ _ _ c.stackRead.extent (by change _ ≤ 512; decide) p hit)
    exact (out.cells p scratch dest).trans (w.beforePublication rfl p noStack noX)
  · intro p saved
    have scratch (hit : (multiplierScratch s).Contains p) : False :=
      regionSlices_disjoint _ 176 32 400 104 c.stackRead.extent (by decide) (by change 504 ≤ 512; decide)
        p ⟨hit, saved⟩
    have result (hit : (k.result.region s).Contains p) : False := by
      cases k
      · have dst : (FieldSlot.x.region s).Contains p := hit
        have shape : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by
          simp [FieldSlot.region, regionSlice, outputAt]
        rw [shape] at dst
        exact c.stackOutput p ⟨regionSlice_inside _ 400 104 c.stackRead.extent
          (by change 504 ≤ 512; decide) p saved,
          regionSlice_inside _ 0 32 c.outputRead.extent (by change 32 ≤ 96; decide) p dst⟩
      all_goals
        first
        | exact regionSlices_disjoint _ 240 32 400 104 c.stackRead.extent (by decide)
            (by change 504 ≤ 512; decide) p ⟨hit, saved⟩
        | exact regionSlices_disjoint _ 272 32 400 104 c.stackRead.extent (by decide)
            (by change 504 ≤ 512; decide) p ⟨hit, saved⟩
        | exact regionSlices_disjoint _ 304 32 400 104 c.stackRead.extent (by decide)
            (by change 504 ≤ 512; decide) p ⟨hit, saved⟩
    exact (out.cells p scratch result).trans (w.saved p saved)

end Discv5.Imported.Secp256k1LiftX.RISCV64
