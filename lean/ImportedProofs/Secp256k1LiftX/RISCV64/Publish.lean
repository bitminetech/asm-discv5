import ImportedProofs.Secp256k1LiftX.RISCV64.ChooseSign

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs SizedWindows)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (run read_limbs_of_agreement)
open Crypto.X25519.Invert.RISCV64 (observations)

def outX (s : CPU) : Region := regionSlice (outputAt s) 0 32
def outY (s : CPU) : Region := regionSlice (outputAt s) 32 32
def outZ (s : CPU) : Region := regionSlice (outputAt s) 64 32

def published (s : CPU) : CPU := run WriteSite.result.code s

def outputPoint (s t : CPU) : ProjectivePoint :=
  ⟨(readLimbs t.mem (outX s).base).value, (readLimbs t.mem (outY s).base).value, (readLimbs t.mem (outZ s).base).value⟩

private theorem publish_apart {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) : PublishSeparation t := by
  have yValid := regionSlice_valid (outputAt s) 32 32 c.outputRead.extent (by change 64 ≤ 96; decide)
  have zValid := regionSlice_valid (outputAt s) 64 32 c.outputRead.extent (by change 96 ≤ 96; decide)
  have stackInside := regionSlice_inside (stackAt s) 272 32 c.stackRead.extent (by change 304 ≤ 512; decide)
  have codeInside := regionSlice_inside (imageAt s) 0x1090 32 c.imageRead.extent (by change 0x1090 + 32 ≤ 0x11f8; decide)
  have yInside := regionSlice_inside (outputAt s) 32 32 c.outputRead.extent (by change 64 ≤ 96; decide)
  have zInside := regionSlice_inside (outputAt s) 64 32 c.outputRead.extent (by change 96 ≤ 96; decide)
  have yFrom (i : Nat) (hi : i < 4) (j : Fin 8) :
      (stackAt s).Contains (t.reg 2 + BitVec.ofNat 64 (64 + 8 * i) + BitVec.ofNat 64 j.val) := by
    have atByte : t.reg 2 + BitVec.ofNat 64 (64 + 8 * i) + BitVec.ofNat 64 j.val =
        (regionSlice (stackAt s) 272 32).base + BitVec.ofNat 64 (8 * i + j.val) := by
      rw [w.stack]
      simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
      have step : (stackAt s).base + 272#64 = s.reg 2 - 304#64 + 64#64 := stackAddress s 64
      simp only [← BitVec.add_assoc] at *
      rw [step]
    rw [atByte]
    apply stackInside
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stackRead.extent (by change 304 ≤ 512; decide))
      _ (by change _ < 32; omega)
  have zFrom (i : Nat) (hi : i < 4) (j : Fin 8) :
      (imageAt s).Contains (t.reg 27 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val) := by
    have atByte : t.reg 27 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val =
        (regionSlice (imageAt s) 0x1090 32).base + BitVec.ofNat 64 (8 * i + j.val) := by
      rw [w.pool]
      simp only [regionSlice, imageAt, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [BitVec.add_assoc s.pc 0x1068#64 40#64, show 0x1068#64 + 40#64 = 0x1090#64 by decide +kernel]
    rw [atByte]
    apply codeInside
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.imageRead.extent (by change 0x1090 + 32 ≤ 0x11f8; decide))
      _ (by change _ < 32; omega)
  constructor
  · intro i hi j
    rw [w.output]
    exact outside_delta (outY s) yValid _ (fun hit => c.stackOutput _ ⟨yFrom i hi j, yInside _ hit⟩)
  · intro i hi j
    rw [w.output]
    exact outside_delta (outY s) yValid _ (fun hit => c.outputImage _ ⟨yInside _ hit, zFrom i hi j⟩)
  · intro i hi j
    rw [w.output]
    exact outside_delta (outZ s) zValid _ (fun hit => c.outputImage _ ⟨zInside _ hit, zFrom i hi j⟩)

private theorem publish_windows {s t : CPU} {events : List (List Access)}
    (w : WorkingState s t events) (c : EntryResources s) :
    SizedWindows 96 [2, 27] [9] t := by
  constructor
  · intro reg member off even fits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [w.stack, ← stackAddress]
      exact w.replay.keeps_access _ (c.stackRead.window _ (by omega) (by change _ ≤ 512; omega))
    · rw [w.pool]
      have cfg := Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice c.imageRead 0x1068 96
        (by decide) (by change 0x1068 + 96 ≤ 0x11f8; decide)
      exact w.replay.keeps_access _ (cfg.window off even fits)
  · intro reg member off even fits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst reg
    rw [w.output]
    exact w.replay.keeps_access _ (c.outputWrite.window off even fits)

structure Published (s t : CPU) (events : List (List Access)) : Prop where
  state : WorkingState s (published t) (events ++ observations WriteSite.result.code t) true
  pc : (published t).pc = s.pc + BitVec.ofNat 64 0x2a8
  status : (published t).reg 10 = 0#64
  result : outputPoint s (published t) =
    ⟨encodeMont prime (coordinateInput s).value, selectedY s, 0x1000003d1⟩

attribute [local irreducible] published

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem publish {s t : CPU} {events : List (List Access)} (ready : PublishReady s t events)
    (c : EntryResources s) (constants : Constants s) : Published s t events := by
  let v := published t
  have w := ready.state
  have path : Crypto.RISCV64.Linked.Replay (images s.pc) t (observations WriteSite.result.code t) v := by
    unfold v published
    exact WriteSite.result.replay (windows := publish_windows w c) ready.pc (c.ready.after w.replay)
  have eff : LocalWrites .result t v := by
    unfold v published
    exact WriteSite.result.register_effect t
  have memory := publish_effect t (publish_apart w c)
  have yBase : t.reg 2 + 64#64 = (FieldSlot.region s (.work 272)).base := by
    rw [w.stack]
    exact (stackAddress s 64).symm
  have zBase : t.reg 27 + 40#64 = (FieldSlot.region s (.image 0x1090)).base := by
    rw [w.pool]
    change (s.pc + 0x1068#64) + 40#64 = s.pc + 0x1090#64
    rw [BitVec.add_assoc]
    rfl
  let y := (FieldSlot.work 272).contents s t
  let z := (FieldSlot.image 0x1090).contents s t
  let inner := writeLimbs t.mem (outY s).base y
  have mem : v.mem = writeLimbs inner (outZ s).base z := by
    unfold v published
    rw [memory, WriteSite.writes, w.output, yBase, zBase]
    rfl
  have yValid : (outY s).Valid := regionSlice_valid _ _ _ c.outputRead.extent (by change 64 ≤ 96; decide)
  have zValid : (outZ s).Valid := regionSlice_valid _ _ _ c.outputRead.extent (by change 96 ≤ 96; decide)
  have yOutside (p : Addr) (h : ¬ (outY s).Contains p) : inner.cells p = t.mem.cells p :=
    read_limbs_outside _ _ yValid rfl _ _ h
  have zOutside (p : Addr) (h : ¬ (outZ s).Contains p) : v.mem.cells p = inner.cells p := by
    rw [mem]
    exact read_limbs_outside _ _ zValid rfl _ _ h
  have st : WorkingState s v (events ++ observations WriteSite.result.code t) true := by
    refine ⟨(show _ from w.replay.append path), eff.stack.trans w.stack, eff.output.trans w.output, eff.modulus.trans w.pool, ?_, ?_, ?_⟩
    · intro p stk out
      exact (zOutside p (fun h => out (regionSlice_inside _ 64 32 c.outputRead.extent
        (by change 96 ≤ 96; decide) p h))).trans
        ((yOutside p (fun h => out (regionSlice_inside _ 32 32 c.outputRead.extent
        (by change 64 ≤ 96; decide) p h))).trans (w.cells p stk out))
    · intro impossible
      contradiction
    · intro p saved
      have away : ¬ (outputAt s).Contains p := fun h => c.stackOutput p
        ⟨regionSlice_inside _ 400 104 c.stackRead.extent (by change 504 ≤ 512; decide) p saved, h⟩
      exact (zOutside p (fun h => away (regionSlice_inside _ 64 32 c.outputRead.extent
        (by change 96 ≤ 96; decide) p h))).trans
        ((yOutside p (fun h => away (regionSlice_inside _ 32 32 c.outputRead.extent
        (by change 64 ≤ 96; decide) p h))).trans (w.saved p saved))
  refine ⟨st, ?_, eff.status, ?_⟩
  · change v.pc = _
    rw [eff.pc, ready.pc, BitVec.add_assoc]
    rfl
  · have modX : readLimbs v.mem (outX s).base = (FieldSlot.x.contents s t) := by
      have base : (FieldSlot.x.region s).base = (outX s).base := by
        simp [FieldSlot.region, outX, regionSlice, outputAt]
      unfold FieldSlot.contents
      rw [base]
      apply read_limbs_of_agreement t.mem v.mem (outX s) (regionSlice_valid _ _ _ c.outputRead.extent
        (by change 32 ≤ 96; decide)) (by change 32 ≤ 32; decide)
      intro p hit
      exact (zOutside p (fun h => regionSlices_disjoint _ 0 32 64 32 c.outputRead.extent
        (by decide) (by change 96 ≤ 96; decide) p ⟨hit, h⟩)).trans
        (yOutside p (fun h => regionSlices_disjoint _ 0 32 32 32 c.outputRead.extent
        (by decide) (by change 64 ≤ 96; decide) p ⟨hit, h⟩))
    have modY : readLimbs v.mem (outY s).base = y := by
      have same := read_limbs_of_agreement inner v.mem (outY s) yValid (by change 32 ≤ 32; decide) (fun p hit =>
        zOutside p (fun h => regionSlices_disjoint _ 32 32 64 32 c.outputRead.extent
          (by decide) (by change 96 ≤ 96; decide) p ⟨hit, h⟩))
      exact same.trans (read_written _ _ _)
    have modZ : readLimbs v.mem (outZ s).base = z := by
      rw [mem, read_written]
    have one : z.value = 0x1000003d1 :=
      (congrArg Words.value (w.image_limbs c 0x1090 (by change 0x1090 + 32 ≤ 0x11f8; decide))).trans constants.one
    change outputPoint s v = _
    rw [outputPoint, modX, modY, modZ, ready.x, show y.value = _ from ready.y, one]

end Discv5.Imported.Secp256k1LiftX.RISCV64
