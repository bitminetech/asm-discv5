import ImportedProofs.Secp256k1Decompress.RISCV64.Reject
import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.RISCV64 (Readable Writable read_limbs_of_agreement read_word_of_agreement run)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Secp256k1LiftX (ProjectivePoint montgomeryPoint prime liftX)
open Secp256k1LiftX.RISCV64 (outputPoint outX outY outZ)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (WrapperEntry callStack callInput callOutput callImage
  fieldRecord exponentRecord xValue yValue zValue codeRegion Readable.slice Readable.replay Writable.slice Writable.replay)

def affineEntry (t : CPU) := run (affineArguments ++ [affineCall]) (reject.step t)

private theorem affine_data (s : CPU) : DataGrants (affineArguments ++ [affineCall]) s := by
  repeat' constructor

theorem Entry.affine_start {s t : CPU} {events : List (List Access)} (h : Entry s)
    (ret : LiftReturned s t) (accepted : t.reg 10 = 0#64) (path : Replay (images s.pc) s events t) :
    Replay (images s.pc) s ((events ++ observations [reject] t) ++
      observations (affineArguments ++ [affineCall]) (reject.step t)) (affineEntry t) := by
  have first : Replay (images s.pc) t (observations [reject] t) (reject.step t) :=
    wrapper_replay (wrapper_paths s.pc).2.2.1 ret.pc (path.keeps_code h.loaded)
      (path.keeps_exec (h.executable .decompress)) (by constructor <;> trivial)
  have prior := path.append first
  have pc : (reject.step t).pc = s.pc + BitVec.ofNat 64 0x2c := by
    rw [(reject_effect t).1, if_pos accepted, ret.pc, BitVec.add_assoc]
    rfl
  exact prior.append (wrapper_replay (wrapper_paths s.pc).2.2.2.1 pc (prior.keeps_code h.loaded)
    (prior.keeps_exec (h.executable .decompress)) (affine_data _))

structure AffinePointers (s t : CPU) : Prop where
  pc : (affineEntry t).pc = s.pc + 0x2220#64
  lr : (affineEntry t).reg 1 = s.pc + 0x34#64
  sp : (affineEntry t).reg 2 = s.reg 2 - 272#64
  point : (affineEntry t).reg 11 = s.reg 2 - 272#64
  xy : (affineEntry t).reg 10 = s.reg 2 - 176#64
  output : (affineEntry t).reg 18 = s.reg 11
  memory : (affineEntry t).mem = t.mem

theorem affine_pointers {s t : CPU} (ret : LiftReturned s t) (accepted : t.reg 10 = 0#64) :
    AffinePointers s t := by
  have branch := reject_effect t
  have args := affine_effect (reject.step t)
  have block (r : Crypto.RISCV64.Reg) : (reject.step t).reg r = t.reg r :=
    congrArg (fun regs => (CPU.mk 0 regs t.mem).reg r) branch.2.1
  have pc : (reject.step t).pc = s.pc + 0x2c#64 := by
    rw [branch.1, if_pos accepted, ret.pc, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, args.stack.trans ((block _).trans ret.sp), args.input.trans ((block _).trans ret.sp),
    ?_, args.savedOutput.trans ((block _).trans ret.savedOutput), args.memory.trans branch.2.2⟩
  · change (run (affineArguments ++ [affineCall]) (reject.step t)).pc = _
    rw [args.pc, pc, BitVec.add_assoc]
    rfl
  · change (run (affineArguments ++ [affineCall]) (reject.step t)).reg 1 = _
    rw [args.lr, pc, BitVec.add_assoc]
    rfl
  · change (run (affineArguments ++ [affineCall]) (reject.step t)).reg 10 = _
    rw [args.output, block, ret.sp]
    bv_omega

structure AffineRegions (s u : CPU) : Prop where
  scratch : callStack u = regionSlice (stack s) 128 384
  point : callInput u = regionSlice (stack s) 512 96
  xy : callOutput u = regionSlice (stack s) 608 64
  image : callImage u = regionSlice (linked s) 0x2220 0x918
  field : fieldRecord u = regionSlice (linked s) 0x29c8 72
  exponent : exponentRecord u = regionSlice (linked s) 0x2b18 32

theorem affine_regions {s t : CPU} (ptr : AffinePointers s t) : AffineRegions s (affineEntry t) := by
  constructor
  · unfold callStack stack
    rw [ptr.sp, stackRegion_slice _ _ _ _ (by decide), stackRegion, BitVec.sub_sub]
    rfl
  · unfold callInput stack
    rw [ptr.point, stackRegion_slice _ _ _ _ (by decide)]
  · unfold callOutput stack
    rw [ptr.xy, stackRegion_slice _ _ _ _ (by decide)]
  · unfold callImage linked regionSlice
    rw [ptr.pc]
  · unfold fieldRecord callImage linked regionSlice
    rw [ptr.pc, BitVec.add_assoc]
    rfl
  · unfold exponentRecord callImage linked regionSlice
    rw [ptr.pc, BitVec.add_assoc]
    rfl

attribute [local irreducible] affineEntry liftState in
set_option maxHeartbeats 2000000 in
theorem affine_coords {s t : CPU} {point : ProjectivePoint} (ptr : AffinePointers s t)
    (valid : outputPoint (liftState s) t = montgomeryPoint point) :
    xValue (affineEntry t) = (montgomeryPoint point).x ∧
    yValue (affineEntry t) = (montgomeryPoint point).y ∧
    zValue (affineEntry t) = (montgomeryPoint point).z := by
  have address : (affineEntry t).reg 11 = (liftState s).reg 10 := by rw [ptr.point, (lift_entry s).output]
  refine ⟨?_, ?_, ?_⟩
  · simp only [xValue, Discv5.Imported.Secp256k1PointAffine.RISCV64.inputWord,
      Discv5.Imported.Secp256k1PointAffine.RISCV64.ProductSite.coordinate, regionSlice, callInput, show BitVec.ofNat 64 ((0 : Addr).toNat) = 0#64 from rfl, BitVec.add_zero]
    rw [ptr.memory, address]
    have x := congrArg ProjectivePoint.x valid
    change (readLimbs t.mem ((liftState s).reg 10 + 0#64)).value = _ at x
    rwa [BitVec.add_zero] at x
  · change (readLimbs (affineEntry t).mem ((affineEntry t).reg 11 + 32#64)).value = _
    rw [ptr.memory, address]
    exact congrArg ProjectivePoint.y valid
  · change (readLimbs (affineEntry t).mem ((affineEntry t).reg 11 + 64#64)).value = _
    rw [ptr.memory, address]
    exact congrArg ProjectivePoint.z valid

private theorem Entry.affine_image_cells {s t : CPU} (h : Entry s) (ptr : AffinePointers s t)
    (ret : LiftReturned s t) (p : Addr) (hit : (linked s).Contains p) :
    (affineEntry t).mem.cells p = s.mem.cells p := by
  rw [ptr.memory]
  exact h.lift_return_outside ret p (fun stack => h.stackImage p ⟨stack, hit⟩)

private theorem Entry.affine_image_limbs {s t : CPU} (h : Entry s) (ptr : AffinePointers s t)
    (ret : LiftReturned s t) (off : Nat) (fits : off + 32 ≤ 0x2b58) :
    readLimbs (affineEntry t).mem (s.pc + BitVec.ofNat 64 off) = readLimbs s.mem (s.pc + BitVec.ofNat 64 off) :=
  read_limbs_of_agreement s.mem (affineEntry t).mem (regionSlice (linked s) off 32)
    (regionSlice_valid _ _ _ h.imageRead.extent fits) (by change 32 ≤ 32; decide)
    (fun p hit => h.affine_image_cells ptr ret p (regionSlice_inside _ _ _ h.imageRead.extent fits p hit))

attribute [local irreducible] affineEntry liftState in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem Entry.admit_affine {s t : CPU} {events : List (List Access)} {point : ProjectivePoint}
    (h : Entry s) (table : LiftTable s) (exponent : (readLimbs s.mem (s.pc + 0x2b18#64)).value =
      Secp256k1PointAffine.inverseExponent)
    (exec : ∀ r, s.mem.canExec (codeRegion (s.pc + 0x2220#64) r).base
      (codeRegion (s.pc + 0x2220#64) r).bytes = true)
    (wave : Replay (images s.pc) s events t) (ret : LiftReturned s t)
    (accepted : t.reg 10 = 0#64) (valid : outputPoint (liftState s) t = montgomeryPoint point) :
    WrapperEntry (affineEntry t) := by
  let u := affineEntry t
  have path := h.affine_start ret accepted wave
  have ptr := affine_pointers ret accepted
  have r := affine_regions ptr
  have st := Readable.replay h.stackRead path
  have wr := Writable.replay h.stackWrite path
  have im := Readable.replay h.imageRead path
  have scratchInside := regionSlice_inside (stack s) 128 384 h.stackRead.extent (by change _ ≤ 784; decide)
  have outputInside := regionSlice_inside (stack s) 608 64 h.stackRead.extent (by change _ ≤ 784; decide)
  have imageInside := regionSlice_inside (linked s) 0x2220 0x918 h.imageRead.extent (by change _ ≤ 0x2b58; decide)
  have top : ((affineEntry t).reg 2).toNat + 272 = (s.reg 2).toNat := by
    rw [ptr.sp]
    exact frame_base_end _ _ (by have := h.room; omega)
  obtain ⟨x, y, z⟩ := affine_coords ptr valid
  have aligned := h.imageRead.aligned
  change s.pc.toNat % 8 = 0 at aligned
  refine {
    image := ?_
    imageValid := ?_
    codeExecutable := ?_
    codeAligned := ?_
    stackRead := ?_
    stackWrite := ?_
    outputRead := ?_
    outputWrite := ?_
    input := ?_
    field := ?_
    exponent := ?_
    stackSize := by have := h.room; omega
    stackAlignment := by have := h.aligned; omega
    returnAligned := ?_
    stackPoint := ?_
    stackOutput := ?_
    stackCode := ?_
    outputPoint := ?_
    outputCode := ?_
    fieldValue := ?_
    n0Value := ?_
    montOne := ?_
    exponentValue := ?_
    xReduced := by
      have reduced : xValue u < prime := by rw [x]; exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
      simpa only [xValue, Discv5.Imported.Secp256k1PointAffine.RISCV64.inputWord,
        Discv5.Imported.Secp256k1PointAffine.RISCV64.ProductSite.coordinate, regionSlice, show BitVec.ofNat 64 ((0 : Addr).toNat) = 0#64 from rfl, BitVec.add_zero] using reduced
    yReduced := by change yValue u < prime; rw [y]; exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
    zReduced := by change zValue u < prime; rw [z]; exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
  }
  · rw [ptr.pc]
    exact loaded_affine (path.keeps_code h.loaded)
  · rw [r.image]
    exact regionSlice_valid _ _ _ h.imageRead.extent (by change _ ≤ 0x2b58; decide)
  · intro part
    rw [Arm64.Memory.canExec, allPerm_eq_of_perm path.keeps_permissions, ptr.pc]
    exact exec part
  · rw [ptr.pc, BitVec.toNat_add]
    change (s.pc.toNat + 0x2220) % 2 ^ 64 % 2 = 0
    omega
  · rw [r.scratch]; exact Readable.slice st _ _ (by decide) (by change _ ≤ 784; decide)
  · rw [r.scratch]; exact Writable.slice wr _ _ (by decide) (by change _ ≤ 784; decide)
  · rw [r.xy]; exact Readable.slice st _ _ (by decide) (by change _ ≤ 784; decide)
  · rw [r.xy]; exact Writable.slice wr _ _ (by decide) (by change _ ≤ 784; decide)
  · rw [r.point]; exact Readable.slice st _ _ (by decide) (by change _ ≤ 784; decide)
  · rw [r.field]; exact Readable.slice im _ _ (by decide) (by change _ ≤ 0x2b58; decide)
  · rw [r.exponent]; exact Readable.slice im _ _ (by decide) (by change _ ≤ 0x2b58; decide)
  · rw [ptr.lr, BitVec.toNat_add]
    change (s.pc.toNat + 0x34) % 2 ^ 64 % 2 = 0
    omega
  · rw [r.scratch, r.point]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 784; decide)
  · rw [r.scratch, r.xy]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 784; decide)
  · rw [r.scratch, r.image]; exact disjoint_subsets h.stackImage scratchInside imageInside
  · rw [r.xy, r.point]
    intro p hit
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 784; decide) p ⟨hit.2, hit.1⟩
  · rw [r.xy, r.image]; exact disjoint_subsets h.stackImage outputInside imageInside
  · rw [r.field]
    exact (congrArg (·.value) (h.affine_image_limbs ptr ret 0x29c8 (by decide))).trans table.modulus
  · rw [r.field]
    have word := read_word_of_agreement s.mem u.mem (linked s) h.imageRead.extent
      (h.affine_image_cells ptr ret) 0x29e8 (by change _ ≤ 0x2b58; decide)
    change (u.mem.read64 (s.pc + 0x29c8#64 + 32#64)).toNat = _
    rw [BitVec.add_assoc]
    exact (congrArg BitVec.toNat word).trans table.inverse
  · rw [r.field]
    change (readLimbs u.mem (s.pc + 0x29c8#64 + 40#64)).value = _
    rw [BitVec.add_assoc]
    exact (congrArg (·.value) (h.affine_image_limbs ptr ret 0x29f0 (by decide))).trans table.one
  · rw [r.exponent]
    exact (congrArg (·.value) (h.affine_image_limbs ptr ret 0x2b18 (by decide))).trans exponent

end Discv5.Imported.Secp256k1Decompress.RISCV64
