import ImportedProofs.Secp256k1LiftX.ARM64.Publish
import ImportedProofs.Secp256k1LiftX.ARM64.RootPath
import ImportedProofs.Secp256k1LiftX.ARM64.Admission

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written limbs_preserved)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead read64_eq_of_cells savedRegister)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)

def afterPublish (s : State) := runDecoded Block.publish.ops s
def successReturn (s : State) := runDecoded Block.leave.ops (afterPublish s)

structure OutputGeometry (initial current : State) : Prop where
  address : current.readReg64 .x19 = (outputRegion initial).base
  size : (outputRegion initial).Valid
  saveValid : (savedRegion initial).Valid
  savedSeparate : (outputRegion initial).Disjoint (savedRegion initial)

structure PublishedReturn (base : Word) (initial live : State) : Prop where
  execution : LinkedExecution (images base) live
    (decodedEvents Block.publish.ops live ++ decodedEvents Block.leave.ops (afterPublish live))
    (successReturn live)
  pc : (successReturn live).pc = initial.readReg64 .lr
  sp : (successReturn live).sp = initial.sp
  registers : ∀ i : Fin 12, (successReturn live).readReg64 (savedRegister i.val) =
    initial.readReg64 (savedRegister i.val)
  status : (successReturn live).status = .Running
  resultCode : (successReturn live).readReg64 .x0 = 0#64
  memory : (successReturn live).mem = publishedMemory live
  published : Published live (afterPublish live)
  exitAccess : ExitAccess (afterPublish live)

theorem publish_suffix {base : Word} {initial before : State}
    (pc : before.pc = base + 0x188#64) (loaded : (image base).CodeLoaded before.mem)
    (live : before.status = .Running) (saves : SavedEntry initial before)
    (layout : OutputGeometry initial before)
    (readY : ReadBlock before.mem (valueY before)) (readZ : ReadBlock before.mem (valueOne before))
    (writeY : WriteBlock before.mem (resultY before)) (writeZ : WriteBlock before.mem (resultZ before)) :
    PublishedReturn base initial before := by
  have copy : Published before (afterPublish before) := publish_effect _ readY readZ writeY writeZ
  have donePC : (afterPublish before).pc = base + 0x1bc#64 := by
    rw [copy.pc, pc, BitVec.add_assoc]
    rfl
  have done := copy.status.trans live
  have writePath :=
    Block.publish.replay (images base) .lift rfl pc loaded done
  have frameBase : before.sp + 192#64 = (savedRegion initial).base := by
    rw [saves.stack]
    unfold savedRegion Crypto.HMACSHA256.stackRegion
    dsimp
    bv_omega
  have savedBytes (p : Word) (inside : (savedRegion initial).Contains p) :
      (afterPublish before).mem.cells p = before.mem.cells p := by
    let y := regionSlice (outputRegion initial) 32 32
    let z := regionSlice (outputRegion initial) 64 32
    have yValid : y.Valid := regionSlice_valid _ _ _ layout.size (by change _ ≤ 96; decide)
    have zValid : z.Valid := regionSlice_valid _ _ _ layout.size (by change _ ≤ 96; decide)
    have awayY : ¬ y.Contains p := fun hit => layout.savedSeparate p
      ⟨regionSlice_inside _ 32 32 layout.size (by change _ ≤ 96; decide) p hit, inside⟩
    have awayZ : ¬ z.Contains p := fun hit => layout.savedSeparate p
      ⟨regionSlice_inside _ 64 32 layout.size (by change _ ≤ 96; decide) p hit, inside⟩
    have yAddress : resultY before = y.base := congrArg (· + 32#64) layout.address
    have zAddress : resultZ before = z.base := congrArg (· + 64#64) layout.address
    rw [copy.memory, publishedMemory, yAddress, zAddress]
    exact (cells_preserved _ z _ p (by change 32 ≤ 32; decide) zValid awayZ).trans
      (cells_preserved _ y _ p (by change 32 ≤ 32; decide) yValid awayY)
  have savedWords (i : Fin 12) :
      (afterPublish before).mem.read64 ((afterPublish before).sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) =
        initial.readReg64 (savedRegister i.val) := by
    rw [copy.stack, ← saves.values i]
    apply read64_eq_of_cells
    intro j
    apply savedBytes
    rw [frameBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ layout.saveValid
    change 8 * i.val + j.val < 96
    have := i.isLt
    have := j.isLt
    omega
  have access : ExitAccess (afterPublish before) := by
    constructor
    · rw [copy.stack]
      exact saves.access.aligned
    · intro i
      rw [copy.stack, copy.memory, publishedMemory]
      exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (saves.access.readable i))
  have exited : Exited (afterPublish before) (successReturn before) := exit_effect _ access
  have returned := exited.status.trans done
  have leavePath := Block.leave.replay (images base) .lift rfl donePC (writePath.keeps_code loaded) returned
  refine ⟨writePath.append leavePath, ?_, ?_,
    fun i => (exited.saved i).trans (savedWords i), returned,
    exited.statusCode.trans copy.code, exited.memory.trans copy.memory, copy, access⟩
  · have link := savedWords ⟨1, by decide⟩
    change (afterPublish before).mem.read64 ((afterPublish before).sp + 192#64 + 8#64) =
      initial.readReg64 .lr at link
    rw [BitVec.add_assoc] at link
    exact exited.pc.trans link
  · rw [exited.stack, copy.stack, saves.stack, BitVec.sub_add_cancel]

theorem PublishedReturn.coordinates {base : Word} {initial before : State}
    (done : PublishedReturn base initial before) (layout : OutputGeometry initial before)
    (oneValid : (⟨valueOne before, 32⟩ : Region).Valid)
    (oneOutside : (outputRegion initial).Disjoint ⟨valueOne before, 32⟩) :
    readLimbs (successReturn before).mem (outputRegion initial).base =
        readLimbs before.mem (outputRegion initial).base ∧
    readLimbs (successReturn before).mem (resultY before) = readLimbs before.mem (valueY before) ∧
    readLimbs (successReturn before).mem (resultZ before) = readLimbs before.mem (valueOne before) := by
  let out := outputRegion initial
  let x := regionSlice out 0 32
  let y := regionSlice out 32 32
  let z := regionSlice out 64 32
  let one : Region := ⟨valueOne before, 32⟩
  have xAddress : x.base = out.base := by simp [x, regionSlice]
  have yAddress : resultY before = y.base := congrArg (· + 32#64) layout.address
  have zAddress : resultZ before = z.base := congrArg (· + 64#64) layout.address
  have xv : x.Valid := regionSlice_valid _ 0 32 layout.size (by change _ ≤ 96; decide)
  have yv : y.Valid := regionSlice_valid _ 32 32 layout.size (by change _ ≤ 96; decide)
  have zv : z.Valid := regionSlice_valid _ 64 32 layout.size (by change _ ≤ 96; decide)
  have xy : x.Disjoint y := regionSlices_disjoint _ 0 32 32 32 layout.size
    (by decide) (by change _ ≤ 96; decide)
  have xz : x.Disjoint z := regionSlices_disjoint _ 0 32 64 32 layout.size
    (by decide) (by change _ ≤ 96; decide)
  have yz : y.Disjoint z := regionSlices_disjoint _ 32 32 64 32 layout.size
    (by decide) (by change _ ≤ 96; decide)
  have separate : y.Disjoint one := fun p hp =>
    oneOutside p ⟨regionSlice_inside _ 32 32 layout.size (by change _ ≤ 96; decide) p hp.1, hp.2⟩
  let yValue := readLimbs before.mem (valueY before)
  let memoryY := writeLimbs before.mem y.base yValue
  have oneHeld : readLimbs memoryY (valueOne before) = readLimbs before.mem (valueOne before) := by
    simpa only [BitVec.add_zero] using
      (limbs_preserved before.mem y one yValue 0 (by decide : 32 ≤ 32)
        (by decide : 0 + 32 ≤ 32) yv oneValid separate)
  rw [done.memory, publishedMemory, yAddress, zAddress]
  change readLimbs (writeLimbs memoryY z.base (readLimbs memoryY (valueOne before))) out.base = readLimbs before.mem out.base ∧
    readLimbs (writeLimbs memoryY z.base (readLimbs memoryY (valueOne before))) y.base = yValue ∧
    readLimbs (writeLimbs memoryY z.base (readLimbs memoryY (valueOne before))) z.base =
      readLimbs before.mem (valueOne before)
  rw [oneHeld]
  let zValue := readLimbs before.mem (valueOne before)
  refine ⟨?_, ?_, limbs_written _ _ _⟩
  · change readLimbs (writeLimbs memoryY z.base zValue) out.base = readLimbs before.mem out.base
    rw [← xAddress]
    have keptZ := limbs_preserved memoryY z x zValue 0 (by decide : 32 ≤ 32)
      (by decide : 0 + 32 ≤ 32) zv xv (fun p h => xz p ⟨h.2, h.1⟩)
    have keptY := limbs_preserved before.mem y x yValue 0 (by decide : 32 ≤ 32)
      (by decide : 0 + 32 ≤ 32) yv xv (fun p h => xy p ⟨h.2, h.1⟩)
    simpa only [BitVec.add_zero] using keptZ.trans keptY
  · have kept := limbs_preserved memoryY z y zValue 0 (by decide : 32 ≤ 32)
      (by decide : 0 + 32 ≤ 32) zv yv (fun p h => yz p ⟨h.2, h.1⟩)
    have wrote := limbs_written before.mem y.base yValue
    simpa only [BitVec.add_zero] using
      ((show readLimbs (writeLimbs memoryY z.base zValue) (y.base + 0#64) =
          readLimbs memoryY (y.base + 0#64) from kept).trans (by simpa only [BitVec.add_zero] using wrote))

end Discv5.Imported.Secp256k1LiftX.ARM64
