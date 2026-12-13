import ImportedProofs.Secp256k1PublicKey.ARM64.MemoryFrame
import ImportedProofs.Secp256k1PublicKey.ARM64.StackLayout
import ImportedProofs.Secp256k1PublicKey.ARM64.Serial

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointMul.ARM64 (Invocation inputPoint scalarAt source Reduced view_reg value_view point_view)
open Secp256k1PointAdd.ARM64 (pointAt ValueAt)

structure GeneratorPool (base : Addr) (initial : State) : Prop where
  xyValid : (generatorXYTable base).Valid
  zValid : (generatorZTable base).Valid
  awayXY : (completeStack initial).Disjoint (generatorXYTable base)
  awayZ : (completeStack initial).Disjoint (generatorZTable base)
  x : (readLimbs initial.mem (generatorXYTable base).base).value = generatorXM
  y : (readLimbs initial.mem ((generatorXYTable base).base + 32#64)).value = generatorYM
  z : (readLimbs initial.mem (generatorZTable base).base).value = generatorZM

private theorem mul_registers (s : State) :
    (execute mulBranch s).readReg64 .x1 = s.readReg64 .x1 ∧
    (execute mulBranch s).readReg64 .x2 = s.readReg64 .x2 ∧ (execute mulBranch s).mem = s.mem := by
  simp [mulBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

structure MulInput (base : Addr) (initial decision : State) : Prop where
  prepare : PrepareMemory decision
  scalar : ∀ inv : Invocation (mulBase base), inv.cpu = mulEntryView base (runDecoded prepareMul decision) →
    scalarAt inv.cpu = scalarOf initial
  point : ∀ inv : Invocation (mulBase base), inv.cpu = mulEntryView base (runDecoded prepareMul decision) →
    inputPoint inv = generator
  rawPoint : pointAt (execute mulBranch (runDecoded prepareMul decision)).mem
    (source (execute mulBranch (runDecoded prepareMul decision))).base = generator
  reduced : Reduced (execute mulBranch (runDecoded prepareMul decision)).mem
    (source (execute mulBranch (runDecoded prepareMul decision))).base

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem mul_input {base : Addr} {s t : State} (entry : EntryMemory base s)
    (permissions : PrepareEntry base s) (pool : GeneratorPool base s)
    (available : 1312 ≤ s.sp.toNat) (d : Dispatched base s t) (valid : validScalar (scalarOf s)) :
    MulInput base s t := by
  have resources := permissions.resources entry d valid
  obtain ⟨grants, effects⟩ := resources.effects
  have prepared := prepare_effect t resources.aligned grants
  have pc : t.pc = base + 0x74#64 := by
    unfold scalarOf at valid
    rw [d.pc, if_pos valid]
  let x := block (t.pc + 0x1ba4#64)
  let y := block (t.pc + 0x1bc4#64)
  let z := block (t.pc + 0x1afc#64)
  have xEq : x = regionSlice (generatorXYTable base) 0 32 := by
    simp [x, pc, generatorXYTable, regionSlice, BitVec.add_assoc]
  have yEq : y = regionSlice (generatorXYTable base) 32 32 := by
    simp [y, pc, generatorXYTable, regionSlice, BitVec.add_assoc]
  have zEq : z = generatorZTable base := by
    simp [z, pc, generatorZTable, BitVec.add_assoc]
  have xv : x.Valid := xEq.symm ▸ regionSlice_valid _ _ _ pool.xyValid (by change 32 ≤ 64; decide)
  have yv : y.Valid := yEq.symm ▸ regionSlice_valid _ _ _ pool.xyValid (by change 64 ≤ 64; decide)
  have zv : z.Valid := zEq.symm ▸ pool.zValid
  have stackValid : (⟨t.sp, 384⟩ : Region).Valid := by
    rw [d.stack]
    exact stackRegion_valid _ _ entry.available
  have stackSub (p : Addr) (h : (⟨t.sp, 384⟩ : Region).Contains p) : (completeStack s).Contains p := by
    have regionEq : (⟨t.sp, 384⟩ : Region) = localFrame s := by rw [d.stack]; rfl
    rw [regionEq, localFrameSlice] at h
    exact regionSlice_inside _ 928 384 (stackRegion_valid _ _ available) (by change _ ≤ 1312; decide) p h
  have spillSub (p : Addr) (h : (spills s).Contains p) : (completeStack s).Contains p := by
    rw [preservedSpillsSlice] at h
    exact regionSlice_inside _ 1216 96 (stackRegion_valid _ _ available) (by change _ ≤ 1312; decide) p h
  have inXY (r : Region) (i : Nat) (eq : r = regionSlice (generatorXYTable base) i 32)
      (fit : i + 32 ≤ 64) (p : Addr) (inside : r.Contains p) :
      (generatorXYTable base).Contains p := by
    rw [eq] at inside
    exact regionSlice_inside _ _ _ pool.xyValid fit p inside
  have ax : (⟨t.sp, 384⟩ : Region).Disjoint x :=
    fun p hp => pool.awayXY p ⟨stackSub p hp.1, inXY x 0 xEq (by decide) p hp.2⟩
  have ay : (⟨t.sp, 384⟩ : Region).Disjoint y :=
    fun p hp => pool.awayXY p ⟨stackSub p hp.1, inXY y 32 yEq (by decide) p hp.2⟩
  have az : (⟨t.sp, 384⟩ : Region).Disjoint z :=
    fun p hp => pool.awayZ p ⟨stackSub p hp.1, zEq ▸ hp.2⟩
  have spillValid : (spills s).Valid := stackRegion_valid _ _ (by omega)
  have xyKept : KeepsRegion t.mem s.mem (generatorXYTable base) := by
    intro p hp
    rw [d.memory]
    exact spill_cells spillValid (fun hs => pool.awayXY p ⟨spillSub p hs, hp⟩)
  have zKept : KeepsRegion t.mem s.mem (generatorZTable base) := by
    intro p hp
    rw [d.memory]
    exact spill_cells spillValid (fun hs => pool.awayZ p ⟨spillSub p hs, hp⟩)
  have values := effects.localValues stackValid xv yv zv ax ay az
  let site := runDecoded prepareMul t
  let child := execute mulBranch site
  have childInput (r : Arm64.Reg) (which : r = .x1 ∨ r = .x2) :
      child.readReg64 r = site.readReg64 r := by
    rcases which with rfl | rfl
    · exact (mul_registers site).1
    · exact (mul_registers site).2.1
  have childMemory : child.mem = site.mem := (mul_registers site).2.2
  have sx : (readLimbs child.mem (source child).base).value = generatorXM := by
    have row := congrArg (fun w : Crypto.P256.ModAdd.Words × Crypto.P256.ModAdd.Words ×
        Crypto.P256.ModAdd.Words × Crypto.P256.ModAdd.Words => w.2.1) values
    change readLimbs site.mem (t.sp + 32#64) = readLimbs t.mem x.base at row
    have keep := xyKept.limbs pool.xyValid 0 (by change 32 ≤ 64; decide)
    rw [xEq] at row
    change (readLimbs child.mem (child.readReg64 .x2)).value = _
    rw [childMemory, childInput .x2 (Or.inr rfl), prepared.generator, row]
    change (readLimbs t.mem ((generatorXYTable base).base + BitVec.ofNat 64 0)).value = _
    rw [keep]
    simpa using pool.x
  have sy : (readLimbs child.mem ((source child).base + 32#64)).value = generatorYM := by
    have row := congrArg (fun w : Crypto.P256.ModAdd.Words × Crypto.P256.ModAdd.Words ×
        Crypto.P256.ModAdd.Words × Crypto.P256.ModAdd.Words => w.2.2.1) values
    change readLimbs site.mem (t.sp + 64#64) = readLimbs t.mem y.base at row
    rw [yEq] at row
    change (readLimbs child.mem (child.readReg64 .x2 + 32#64)).value = _
    rw [childMemory, childInput .x2 (Or.inr rfl), prepared.generator, BitVec.add_assoc, show 32#64 + 32#64 = 64#64 by decide,
      row, show (regionSlice (generatorXYTable base) 32 32).base =
        (generatorXYTable base).base + BitVec.ofNat 64 32 from rfl,
      xyKept.limbs pool.xyValid 32 (by change 64 ≤ 64; decide)]
    exact pool.y
  have sz : (readLimbs child.mem ((source child).base + 64#64)).value = generatorZM := by
    have row := congrArg (fun w : Crypto.P256.ModAdd.Words × Crypto.P256.ModAdd.Words ×
        Crypto.P256.ModAdd.Words × Crypto.P256.ModAdd.Words => w.2.2.2) values
    change readLimbs site.mem (t.sp + 96#64) = readLimbs t.mem z.base at row
    rw [zEq] at row
    change (readLimbs child.mem (child.readReg64 .x2 + 64#64)).value = _
    rw [childMemory, childInput .x2 (Or.inr rfl), prepared.generator, BitVec.add_assoc, show 32#64 + 64#64 = 96#64 by decide, row]
    have keep := zKept.limbs pool.zValid 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at keep
    exact (congrArg Crypto.P256.ModAdd.Words.value keep).trans pool.z
  have reduced : Reduced child.mem (source child).base := by
    constructor
    · change (readLimbs child.mem (source child).base).value < _
      rw [sx]
      exact generator_reduced.1
    · change (readLimbs child.mem ((source child).base + 32#64)).value < _
      rw [sy]
      exact generator_reduced.2.1
    · change (readLimbs child.mem ((source child).base + 64#64)).value < _
      rw [sz]
      exact generator_reduced.2.2
  have rawPoint : pointAt child.mem (source child).base = generator := by
    change Secp256k1PointDouble.montgomeryPoint (readLimbs child.mem (source child).base).value
      (readLimbs child.mem ((source child).base + 32#64)).value
      (readLimbs child.mem ((source child).base + 64#64)).value = generator
    rw [sx, sy, sz]
    exact generator_decode
  refine ⟨grants, ?_, ?_, rawPoint, reduced⟩
  · intro inv cpu
    have row := congrArg Prod.fst values
    change readLimbs site.mem t.sp = Crypto.P256.PointLoad.ARM64.limbs t at row
    change Secp256k1PointMul.ARM64.ValueAt inv.cpu.mem (inv.cpu.readReg64 .x1) = _
    rw [cpu, mulEntryView, view_reg, value_view, childMemory, childInput .x1 (Or.inl rfl), prepared.scalar]
    change (readLimbs site.mem t.sp).value = _
    rw [row, d.scalar]
    rfl
  · intro inv cpu
    rw [inputPoint, cpu, mulEntryView, point_view]
    simpa only [source, view_reg] using rawPoint

end Discv5.Imported.Secp256k1PublicKey.ARM64
