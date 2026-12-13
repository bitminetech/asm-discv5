import ImportedProofs.Secp256k1PublicKey.RISCV64.EntryValues
import ImportedProofs.Secp256k1PublicKey.RISCV64.PrepareAuthority
import ImportedProofs.Secp256k1PublicKey.RISCV64.MultiplyView

set_option maxRecDepth 12000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Secp256k1PointAffine.RISCV64 (limbs_region)

def generatorXY (u : CPU) : Region := ⟨u.pc + 0x2c4a#64, 64⟩
def generatorZ (u : CPU) : Region := ⟨u.pc + 0x2b7a#64 + 40#64, 32⟩
def preparedArea (u : CPU) : Region := ⟨u.reg 2, 128⟩

structure PrepareInputs (s : CPU) : Prop where
  extent : (preparedArea s).Valid
  xyValid : (generatorXY s).Valid
  zValid : (generatorZ s).Valid
  xyOutside : (preparedArea s).Disjoint (generatorXY s)
  zOutside : (preparedArea s).Disjoint (generatorZ s)
  x : (readLimbs s.mem (generatorXY s).base).value = generatorXM
  y : (readLimbs s.mem ((generatorXY s).base + 32#64)).value = generatorYM
  z : (readLimbs s.mem (generatorZ s).base).value = generatorZM

private theorem read_written (m : Memory) (p : Addr) (f : Nat → Addr) (n i : Nat)
    (bounds : i + 4 ≤ n) (fit : 8 * n < 2 ^ 64) :
    readLimbs (writeWords m p f n) (p + BitVec.ofNat 64 (8 * i)) =
      ⟨f i, f (i + 1), f (i + 2), f (i + 3)⟩ := by
  simp only [readLimbs, BitVec.add_assoc, ← BitVec.ofNat_add]
  have w0 := writeWords_word m p f n i (by omega) fit
  have w1 := writeWords_word m p f n (i + 1) (by omega) fit
  have w2 := writeWords_word m p f n (i + 2) (by omega) fit
  have w3 := writeWords_word m p f n (i + 3) (by omega) fit
  rw [Nat.mul_add] at w1 w2 w3
  rw [w0, w1, w2, w3]

private theorem words_frame (m : Memory) (r : Region) (valid : r.Valid)
    (f : Nat → Addr) (n : Nat) (fit : 8 * n ≤ r.bytes)
    (p : Addr) (outside : ¬r.Contains p) :
    (writeWords m r.base f n).cells p = m.cells p :=
  writeWords_outside _ _ _ _ _ (fit.trans (caller_outside_delta _ valid _ outside))

theorem PrepareInputs.sources {s : CPU} (h : PrepareInputs s) : SourcesAway s := by
  constructor
  · intro i hi j
    rw [(xy_controls s).2.1, (xy_controls s).2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have v := regionSlice_valid _ 32 64 h.extent (by decide : 32 + 64 ≤ 128)
    exact caller_outside_delta _ v _ (fun present =>
      h.xyOutside _ ⟨regionSlice_inside _ 32 64 h.extent (by decide : 32 + 64 ≤ 128) _ present,
        caller_region_contains_offset _ h.xyValid _ (by change _ < 64; have := j.isLt; omega)⟩)
  · intro i hi j
    rw [(z_controls s).2.1, (z_controls s).2.2.1, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_assoc (s.pc + 0x2b7a#64 + 40#64), ← BitVec.ofNat_add]
    have v := regionSlice_valid _ 96 32 h.extent (by decide : 96 + 32 ≤ 128)
    exact caller_outside_delta _ v _ (fun present =>
      h.zOutside _ ⟨regionSlice_inside _ 96 32 h.extent (by decide : 96 + 32 ≤ 128) _ present,
        caller_region_contains_offset _ h.zValid _ (by change _ < 32; have := j.isLt; omega)⟩)

structure PreparedValues (s t : CPU) : Prop where
  machine : Prepared s t
  scalar : (readLimbs t.mem (s.reg 2)).value = (comparisonWords s).value
  x : (readLimbs t.mem (s.reg 2 + 32#64)).value = generatorXM
  y : (readLimbs t.mem (s.reg 2 + 64#64)).value = generatorYM
  z : (readLimbs t.mem (s.reg 2 + 96#64)).value = generatorZM
  frame : ∀ p, ¬(preparedArea s).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem PrepareInputs.values {s : CPU} (h : PrepareInputs s) :
    PreparedValues s (Crypto.X25519.Invert.RISCV64.execute prepareOps s) := by
  let t := Crypto.X25519.Invert.RISCV64.execute prepareOps s
  have motion := prepare_values s h.sources
  let k := regionSlice (preparedArea s) 0 32
  let x := regionSlice (preparedArea s) 32 64
  let z := regionSlice (preparedArea s) 96 32
  have ext {off n : Nat} (fit : off + n ≤ 128) :
    (regionSlice (preparedArea s) off n).Valid := regionSlice_valid _ _ _ h.extent fit
  have inc {off n : Nat} (fit : off + n ≤ 128) : ∀ p,
    (regionSlice (preparedArea s) off n).Contains p → (preparedArea s).Contains p :=
    regionSlice_inside _ _ _ h.extent fit
  have apart {i n j m : Nat} (disjoint : i + n ≤ j) (fit : j + m ≤ 128) :
      (regionSlice (preparedArea s) i n).Disjoint (regionSlice (preparedArea s) j m) :=
    regionSlices_disjoint _ _ _ _ _ h.extent disjoint fit
  have kBase : k.base = s.reg 2 := BitVec.add_zero _
  have kFrame (p : Addr) (away : ¬k.Contains p) : (capturedMemory s).cells p = s.mem.cells p := by
    unfold capturedMemory
    rw [← kBase]
    exact words_frame _ k (ext (by decide : 0 + 32 ≤ 128)) _ 4 (by change 32 ≤ 32; decide) p away
  have xFrame (p : Addr) (away : ¬x.Contains p) : (zStart s).mem.cells p = (capturedMemory s).cells p := by
    rw [motion.xy]
    exact words_frame _ x (ext (by decide : 32 + 64 ≤ 128)) _ 8 (by change 64 ≤ 64; decide) p away
  have zFrame (p : Addr) (away : ¬z.Contains p) : t.mem.cells p = (zStart s).mem.cells p := by
    rw [motion.z]
    exact words_frame _ z (ext (by decide : 96 + 32 ≤ 128)) _ 4 (by change 32 ≤ 32; decide) p away
  have key : readLimbs (capturedMemory s) k.base = comparisonWords s := by
    rw [kBase, capturedMemory]
    have v := read_written s.mem (s.reg 2) (captureWords s) 4 0 (by decide) (by decide)
    simpa [comparisonWords, captureWords] using v
  have keyEnd : readLimbs t.mem k.base = comparisonWords s := by
    apply Eq.trans (limbs_region (r := k) rfl (ext (by decide : 0 + 32 ≤ 128)) ?_) key
    intro p hit
    exact (zFrame p (fun needed => apart (by decide : 0 + 32 ≤ 96)
      (by decide : 96 + 32 ≤ 128) p ⟨hit,needed⟩)).trans
      (xFrame p (fun needed => apart (by decide : 0 + 32 ≤ 32)
        (by decide : 32 + 64 ≤ 128) p ⟨hit,needed⟩))
  have keptXY {off : Nat} (fit : off + 32 ≤ 64) :
      readLimbs (capturedMemory s) ((generatorXY s).base + BitVec.ofNat 64 off) =
        readLimbs s.mem ((generatorXY s).base + BitVec.ofNat 64 off) := by
    apply limbs_region (r := regionSlice (generatorXY s) off 32) rfl (regionSlice_valid _ _ _ h.xyValid fit)
    intro p hit
    exact kFrame p (fun existsKey => h.xyOutside p ⟨inc (by decide : 0 + 32 ≤ 128) _ existsKey,
      regionSlice_inside _ _ _ h.xyValid fit _ hit⟩)
  have xy (i : Nat) (which : i = 0 ∨ i = 4) :
      readLimbs t.mem (x.base + BitVec.ofNat 64 (8 * i)) =
        readLimbs s.mem ((generatorXY s).base + BitVec.ofNat 64 (8 * i)) := by
    have fit : 8 * i + 32 ≤ 64 := by rcases which with rfl | rfl <;> decide
    calc
      _ = readLimbs (zStart s).mem (x.base + BitVec.ofNat 64 (8 * i)) := by
        have valid := ext (by decide : 32 + 64 ≤ 128)
        apply limbs_region (r := regionSlice x (8 * i) 32) rfl (regionSlice_valid _ _ _ valid fit)
        intro p hit
        exact zFrame p (fun hz => apart (by decide : 32 + 64 ≤ 96)
          (by decide : 96 + 32 ≤ 128) p ⟨regionSlice_inside _ _ _ valid fit _ hit,hz⟩)
      _ = readLimbs (capturedMemory s) ((generatorXY s).base + BitVec.ofNat 64 (8 * i)) := by
        change readLimbs (zStart s).mem (s.reg 2 + 32#64 + BitVec.ofNat 64 (8 * i)) = _
        rw [motion.xy, read_written _ _ _ _ _ (by rcases which with rfl | rfl <;> decide) (by decide)]
        rcases which with rfl | rfl <;> simp [generatorXY, readLimbs, BitVec.add_assoc]
      _ = _ := keptXY fit
  have zEnd : readLimbs t.mem z.base = readLimbs s.mem (generatorZ s).base := by
    calc
      _ = readLimbs (zStart s).mem (generatorZ s).base := by
        have v := read_written (zStart s).mem (s.reg 2 + 96#64) (fun i =>
          (zStart s).mem.read64 (s.pc + 0x2b7a#64 + BitVec.ofNat 64 (40 + 8 * i))) 4 0 (by decide) (by decide)
        rw [BitVec.add_zero] at v
        change readLimbs t.mem (s.reg 2 + 96#64) = _
        rw [motion.z, v, readLimbs]
        have addresses (i : Nat) : s.pc + 0x2b7a#64 + BitVec.ofNat 64 (40 + 8 * i) =
            (generatorZ s).base + BitVec.ofNat 64 (8 * i) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
          rfl
        simp only [Nat.zero_add]
        have zero := (addresses 0).trans (BitVec.add_zero _)
        rw [zero, addresses 1, addresses 2, addresses 3]
      _ = _ := by
        apply limbs_region rfl h.zValid
        intro p hit
        exact (xFrame p (fun hx => h.zOutside p ⟨inc (by decide : 32 + 64 ≤ 128) _ hx,hit⟩)).trans
          (kFrame p (fun hk => h.zOutside p ⟨inc (by decide : 0 + 32 ≤ 128) _ hk,hit⟩))
  have xx := xy 0 (.inl rfl)
  have yy := xy 4 (.inr rfl)
  refine ⟨motion, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← kBase, keyEnd]
  · rw [BitVec.add_zero, BitVec.add_zero] at xx
    rw [show s.reg 2 + 32#64 = x.base from rfl, xx]
    exact h.x
  · rw [show s.reg 2 + 64#64 = x.base + BitVec.ofNat 64 (8 * 4) by
      change s.reg 2 + 64#64 = s.reg 2 + 32#64 + 32#64
      rw [BitVec.add_assoc]; rfl, yy]
    exact h.y
  · rw [show s.reg 2 + 96#64 = z.base from rfl, zEnd]
    exact h.z
  · intro p away
    exact (zFrame p (fun hit => away (inc (by decide : 96 + 32 ≤ 128) _ hit))).trans
      ((xFrame p (fun hit => away (inc (by decide : 32 + 64 ≤ 128) _ hit))).trans
        (kFrame p (fun hit => away (inc (by decide : 0 + 32 ≤ 128) _ hit))))

end Discv5.Imported.Secp256k1PublicKey.RISCV64
