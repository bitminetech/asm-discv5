import ImportedProofs.Secp256k1PointMul.RISCV64.Zero
import ImportedProofs.Secp256k1PointMul.RISCV64.RoundState

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations copy_prefix DataGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable copy_data)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Secp256k1PointDouble (montgomeryDecode montgomeryPoint prime radixInverse FieldElement)
open Secp256k1PointDouble.RISCV64 (copy_pc savedMemory)

set_option maxRecDepth 16000

private theorem one_decodes : montgomeryDecode 0x1000003d1 = 1 := by
  let radix := Crypto.P256.ModMul.radix
  have residue : (0x1000003d1 : Nat) = radix % prime := by decide +kernel
  have coprime : radix.gcd prime = 1 := by decide +kernel
  have bezout := Nat.gcd_eq_gcd_ab radix prime
  rw [coprime] at bezout
  have eq := congrArg (fun x : Int => (x : FieldElement)) bezout
  rw [residue, montgomeryDecode, ZMod.natCast_mod]
  simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, radixInverse, radix] using eq.symm

private theorem infinity_representation : montgomeryPoint 0 0x1000003d1 0 = infinity := by
  simp [montgomeryPoint, one_decodes, infinity, show montgomeryDecode 0 = 0 by simp [montgomeryDecode]]

def coordinate (s : CPU) (i : Fin 3) : Region := regionSlice (localRegion s .accumulator) (32 * i.val) 32

theorem coordinate_base (s : CPU) (i : Fin 3) :
    (coordinate s i).base = coreSP s + BitVec.ofNat 64 (32 * i.val) := by
  unfold coordinate regionSlice
  rw [accumulator_base]

theorem coordinate_valid {base : Addr} (inv : Invocation base) (i : Fin 3) : (coordinate inv.cpu i).Valid :=
  regionSlice_valid _ _ _ (local_valid (stack_valid inv) _) (by
    change 32 * i.val + 32 ≤ 96
    have := i.isLt
    omega)

theorem coordinate_inside {base : Addr} (inv : Invocation base) (i : Fin 3) (p : Addr)
    (hit : (coordinate inv.cpu i).Contains p) : (localRegion inv.cpu .accumulator).Contains p :=
  regionSlice_inside _ _ _ (local_valid (stack_valid inv) _) (by
    change 32 * i.val + 32 ≤ 96
    have := i.isLt
    omega) p hit

theorem coordinate_apart {base : Addr} (inv : Invocation base) (left right : Fin 3) (ne : left ≠ right) :
    (coordinate inv.cpu left).Disjoint (coordinate inv.cpu right) := by
  have order (a b : Fin 3) (h : a.val < b.val) :
      (coordinate inv.cpu a).Disjoint (coordinate inv.cpu b) :=
    regionSlices_disjoint _ _ _ _ _ (local_valid (stack_valid inv) _) (by omega) (by
      change 32 * b.val + 32 ≤ 96
      have := b.isLt
      omega)
  by_cases le : left.val < right.val
  · exact order _ _ le
  · have neq : left.val ≠ right.val := fun h => ne (Fin.ext h)
    exact fun p h => order _ _ (by omega) p ⟨h.2,h.1⟩

theorem seed_window {base : Addr} {inv : Invocation base} {s : CPU}
    (sp : s.reg 2 = coreSP inv.cpu) (mem : LiveMemory inv s) (coord : Fin 3) :
    ∀ j < 4, (Access.write (s.reg 2 + BitVec.ofNat 64 (32 * coord.val + 8 * j)) .double).permitted s.mem = true := by
  intro j hj
  rw [sp, frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  have permissions : Writable s.mem (stack inv.cpu) := ⟨inv.stackWrite.extent, inv.stackWrite.aligned, mem.stackWrite⟩
  exact permissions.window _ (by omega) (by change 592 + (32 * coord.val + 8 * j) + 8 ≤ 992; have := coord.isLt; omega)

def seededX (s : CPU) := execute (zeroCode 0) s
def seededY (s : CPU) := execute oneCode (seededX s)
def seededZ (s : CPU) := execute (zeroCode 64) (seededY s)
def seededAt (s : CPU) := execute startCounter (seededZ s)

def seedEvents (s : CPU) :=
  observations (zeroCode 0) s ++ observations oneCode (seededX s) ++
    observations (zeroCode 64) (seededY s) ++ observations startCounter (seededZ s)

private theorem zero_memory {base : Addr} {inv : Invocation base} {s : CPU}
    (sp : s.reg 2 = coreSP inv.cpu) (i : Fin 3) :
    (execute (zeroCode (32 * i.val)) s).mem = writeWords s.mem (coordinate inv.cpu i).base (fun _ => 0) 4 := by
  rw [zero_effect, coordinate_base, sp]

private theorem seed_zero_frame {base : Addr} {inv : Invocation base} {s : CPU}
    (sp : s.reg 2 = coreSP inv.cpu) (i : Fin 3) (p : Addr) (away : ¬(coordinate inv.cpu i).Contains p) :
    (execute (zeroCode (32 * i.val)) s).mem.cells p = s.mem.cells p := by
  rw [zero_memory sp]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid inv i) p away)

private theorem seed_one {base : Addr} {inv : Invocation base} {s : CPU}
    (sp : s.reg 2 = coreSP inv.cpu) (field : s.reg 27 = (modulus base).base)
    (memory : LiveMemory inv s) :
    DataGrants oneCode s ∧ Crypto.X25519.Invert.RISCV64.CopyResult s (execute oneCode s) 27 2 40 32 4 := by
  have readable : Readable s.mem (modulus base) := ⟨inv.modulusRead.extent, inv.modulusRead.aligned, memory.modulusRead⟩
  refine ⟨copy_data s 27 2 40 32 4 2 4 (by decide) (by decide) ?_ ?_, ?_⟩
  · intro i hi
    rw [field]
    exact readable.window _ (by omega) (by change 40 + 8 * i + 8 ≤ 72; omega)
  · exact seed_window sp memory 1
  · apply copy_prefix s 27 2 40 32 4 2 4 (by decide) (by decide)
    intro i hi j
    rw [field, sp, ← show (coordinate inv.cpu 1).base = coreSP inv.cpu + 32#64 from coordinate_base _ _]
    apply caller_outside_delta _ (coordinate_valid inv 1)
    intro conflict
    apply inv.stackModulus _ ⟨local_inside (stack_valid inv) _ _ (coordinate_inside inv 1 _ conflict), ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.modulusValid _ (by change 40 + 8 * i + j.val < 72; have := j.isLt; omega)

theorem start_counter_effect (s : CPU) : execute startCounter s = (s.advance 4).put 19 255#64 := rfl

private theorem one_memory_value {s t : CPU} {p q : Addr}
    (mem : t.mem = writeWords s.mem p (fun i => s.mem.read64 (q + BitVec.ofNat 64 (8 * i))) 4) :
    ValueAt t.mem p = ValueAt s.mem q := by
  have word (i : Nat) (hi : i < 4) : t.mem.read64 (p + BitVec.ofNat 64 (8 * i)) =
      s.mem.read64 (q + BitVec.ofNat 64 (8 * i)) := by
    rw [mem]
    exact writeWords_word _ _ _ 4 i hi (by decide)
  have low := word 0 (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at low
  unfold ValueAt Secp256k1PointDouble.RISCV64.ValueAt Crypto.P256.ModAdd.RISCV64.readLimbs
  rw [low, word 1 (by decide), word 2 (by decide), word 3 (by decide)]

theorem LiveMemory.initial {base : Addr} (inv : Invocation base) : LiveMemory inv inv.cpu :=
  ⟨inv.loaded, inv.codeExecutable, inv.stackRead.bytes, inv.stackWrite.bytes, inv.modulusRead.bytes,
    inv.b3Read, inv.modulusValue, inv.inverseValue, inv.b3Value⟩

def preludeEvents (s : CPU) : List (List Access) :=
  observations spillCode s ++ observations entrySetup (execute spillCode s) ++
    observations captureCode (openedAt s)

def entryEvents (s : CPU) : List (List Access) := preludeEvents s ++ seedEvents (capturedAt s)

private theorem sameCoord {base : Addr} {inv : Invocation base} {s t : Memory} (i : Fin 3)
    (cells : ∀ p, (coordinate inv.cpu i).Contains p → t.cells p = s.cells p) :
    ValueAt t (coordinate inv.cpu i).base = ValueAt s (coordinate inv.cpu i).base := by
  have eq := readonly_field (coordinate_valid inv i) 0 (by change 32 ≤ 32; decide) cells
  simpa only [BitVec.add_zero] using eq

private theorem coordinates {base : Addr} {inv : Invocation base} {s : CPU}
    {x y z : Nat} (vx : ValueAt s.mem (coordinate inv.cpu 0).base = x)
    (vy : ValueAt s.mem (coordinate inv.cpu 1).base = y)
    (vz : ValueAt s.mem (coordinate inv.cpu 2).base = z) :
    pointAt s.mem (localRegion inv.cpu .accumulator).base = montgomeryPoint x y z := by
  change montgomeryPoint (ValueAt s.mem (localRegion inv.cpu .accumulator).base)
    (ValueAt s.mem ((localRegion inv.cpu .accumulator).base + 32#64))
    (ValueAt s.mem ((localRegion inv.cpu .accumulator).base + 64#64)) = _
  rw [accumulator_base]
  rw [coordinate_base] at vx
  change ValueAt s.mem (coreSP inv.cpu + 0#64) = x at vx
  rw [BitVec.add_zero] at vx
  rw [coordinate_base] at vy vz
  rw [vx, show ValueAt s.mem (coreSP inv.cpu + 32#64) = y from vy,
    show ValueAt s.mem (coreSP inv.cpu + 64#64) = z from vz]

private theorem captured_representation {base : Addr} {inv : Invocation base} {s : CPU} (c : Captured inv s) :
    Reduced s.mem (localRegion inv.cpu .base).base ∧
      pointAt s.mem (localRegion inv.cpu .base).base = pointAt inv.cpu.mem (source inv.cpu).base := by
  have x := c.values 0
  have y := c.values 1
  have z := c.values 2
  change ValueAt s.mem ((localRegion inv.cpu .base).base + 0#64) =
    ValueAt inv.cpu.mem ((source inv.cpu).base + 0#64) at x
  change ValueAt s.mem ((localRegion inv.cpu .base).base + 32#64) =
    ValueAt inv.cpu.mem ((source inv.cpu).base + 32#64) at y
  change ValueAt s.mem ((localRegion inv.cpu .base).base + 64#64) =
    ValueAt inv.cpu.mem ((source inv.cpu).base + 64#64) at z
  rw [BitVec.add_zero, BitVec.add_zero] at x
  refine ⟨⟨x ▸ inv.reduced.x, y ▸ inv.reduced.y, z ▸ inv.reduced.z⟩, ?_⟩
  change montgomeryPoint (ValueAt s.mem (localRegion inv.cpu .base).base)
    (ValueAt s.mem ((localRegion inv.cpu .base).base + 32#64))
    (ValueAt s.mem ((localRegion inv.cpu .base).base + 64#64)) = _
  rw [x,y,z]
  rfl

set_option maxHeartbeats 3900000 in
private theorem seed_replay_steps {base : Addr} {inv : Invocation base} {s x y z t : CPU} {events}
    (capture : Replay (familyAt base) inv.cpu events s) (start : Captured inv s)
    (hx : x = execute (zeroCode 0) s) (hy : y = execute oneCode x)
    (hz : z = execute (zeroCode 64) y) (ht : t = execute startCounter z) :
    Replay (familyAt base) s
      (observations (zeroCode 0) s ++ observations oneCode x ++ observations (zeroCode 64) y ++
        observations startCounter z) t ∧ RoundState inv t 256 := by
  have memS := (LiveMemory.initial inv).keep capture start.outside
  have dx := zero_grants s 0 (seed_window start.stack memS 0)
  have runX : Replay (familyAt base) s (observations (zeroCode 0) s) x :=
    hx.symm ▸ fragment_replay initX_decodes start.pc memS.loaded (memS.code_grants .wrapper) dx
  have frameX (p : Addr) (away : ¬(coordinate inv.cpu 0).Contains p) :
      x.mem.cells p = s.mem.cells p := hx.symm ▸ seed_zero_frame start.stack 0 p away
  have outerX (p : Addr) (away : ¬(stack inv.cpu).Contains p) : x.mem.cells p = s.mem.cells p :=
    frameX p (fun h => away (local_inside (stack_valid inv) .accumulator p (coordinate_inside inv 0 p h)))
  have memX := memS.keep runX outerX
  have regsX (r : Reg) : x.reg r = s.reg r := by
    rw [hx, zero_effect]
    rfl
  have pcX : x.pc = base + 0x78#64 := by
    rw [hx, zero_effect]
    change s.pc + 8#64 = _
    rw [show s.pc = _ from start.pc, BitVec.add_assoc]
    rfl
  have spX := (regsX 2).trans start.stack
  have fldX := (regsX 27).trans start.modulus
  obtain ⟨dy, rawOne⟩ := seed_one spX fldX memX
  have one : Crypto.X25519.Invert.RISCV64.CopyResult x y 27 2 40 32 4 := hy.symm ▸ rawOne
  have runY : Replay (familyAt base) x (observations oneCode x) y :=
    hy.symm ▸ fragment_replay initY_decodes pcX memX.loaded (memX.code_grants .wrapper) dy
  have memoryY : y.mem = writeWords x.mem (coordinate inv.cpu 1).base
      (fun i => x.mem.read64 ((modulus base).base + 40#64 + BitVec.ofNat 64 (8 * i))) 4 := by
    have eq := one.memory
    change y.mem = _ at eq
    rw [spX, fldX] at eq
    rw [coordinate_base]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq
  have frameY (p : Addr) (away : ¬(coordinate inv.cpu 1).Contains p) :
      y.mem.cells p = x.mem.cells p := by
    rw [memoryY]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid inv 1) p away)
  have outerY (p : Addr) (away : ¬(stack inv.cpu).Contains p) : y.mem.cells p = x.mem.cells p :=
    frameY p (fun h => away (local_inside (stack_valid inv) .accumulator p (coordinate_inside inv 1 p h)))
  have memY := memX.keep runY outerY
  have spY := (one.regs _ (by decide)).trans spX
  have pcY : y.pc = base + 0x90#64 := by
    rw [hy]
    rw [oneCode, copy_pc _ _ _ _ _ _ _ _ (by decide), pcX, BitVec.add_assoc]
    rfl
  have dz := zero_grants y 64 (seed_window spY memY 2)
  have runZ : Replay (familyAt base) y (observations (zeroCode 64) y) z :=
    hz.symm ▸ fragment_replay initZ_decodes pcY memY.loaded (memY.code_grants .wrapper) dz
  have frameZ (p : Addr) (away : ¬(coordinate inv.cpu 2).Contains p) :
      z.mem.cells p = y.mem.cells p := hz.symm ▸ seed_zero_frame spY 2 p away
  have outerZ (p : Addr) (away : ¬(stack inv.cpu).Contains p) : z.mem.cells p = y.mem.cells p :=
    frameZ p (fun h => away (local_inside (stack_valid inv) .accumulator p (coordinate_inside inv 2 p h)))
  have memZ := memY.keep runZ outerZ
  have pcZ : z.pc = base + 0x98#64 := by
    rw [hz, zero_effect]
    change y.pc + 8#64 = _
    rw [pcY, BitVec.add_assoc]
    rfl
  have runT : Replay (familyAt base) z (observations startCounter z) t :=
    ht.symm ▸ fragment_replay counter_decodes pcZ memZ.loaded (memZ.code_grants .wrapper) ⟨rfl,trivial⟩
  have memT : t.mem = z.mem := by rw [ht, start_counter_effect]; rfl
  have memReady := memZ.keep runT (fun p _ => congrArg (fun m : Memory => m.cells p) memT)
  have regsZ (r : Reg) : z.reg r = y.reg r := by
    rw [hz, zero_effect]
    rfl
  have regsT (r : Reg) (other : r ≠ 19#5) : t.reg r = z.reg r := by
    rw [ht, start_counter_effect]
    by_cases zero : r = 0
    · subst r
      rfl
    · rw [Crypto.RISCV64.reg_put, if_neg zero, if_neg (show r ≠ 19 from other)]
      rfl
  have sameRegs (r : Reg) (a : r ≠ 19#5) (b : r ≠ 5#5) : t.reg r = s.reg r :=
    (regsT r a).trans ((regsZ r).trans ((one.regs r b).trans (regsX r)))
  have stable (p : Addr) (away : ¬(localRegion inv.cpu .accumulator).Contains p) :
      t.mem.cells p = s.mem.cells p := by
    rw [memT]
    exact (frameZ p (fun h => away (coordinate_inside inv 2 p h))).trans
      ((frameY p (fun h => away (coordinate_inside inv 1 p h))).trans (frameX p (fun h => away (coordinate_inside inv 0 p h))))
  have capturedBase := captured_representation start
  have baseStable (p : Addr) (h : (localRegion inv.cpu .base).Contains p) : t.mem.cells p = s.mem.cells p :=
    stable p (fun bad => local_apart inv .accumulator .base (by decide) p ⟨bad,h⟩)
  have zeroX : ValueAt x.mem (coordinate inv.cpu 0).base = 0 := by
    rw [hx]
    change ValueAt (execute (zeroCode (32 * (0 : Fin 3).val)) s).mem _ = _
    rw [zero_memory start.stack 0]
    exact zero_value _ _
  have zeroZ : ValueAt t.mem (coordinate inv.cpu 2).base = 0 := by
    rw [memT, hz]
    change ValueAt (execute (zeroCode (32 * (2 : Fin 3).val)) y).mem _ = _
    rw [zero_memory spY 2]
    exact zero_value _ _
  have finalX : ValueAt t.mem (coordinate inv.cpu 0).base = 0 := by
    rw [memT]
    exact (sameCoord 0 (fun p h => frameZ p (fun b => coordinate_apart inv 2 0 (by decide) p ⟨b,h⟩))).trans
      ((sameCoord 0 (fun p h => frameY p (fun b => coordinate_apart inv 1 0 (by decide) p ⟨b,h⟩))).trans zeroX)
  have oneY : ValueAt y.mem (coordinate inv.cpu 1).base = 0x1000003d1 := by
    refine (one_memory_value memoryY).trans ?_
    have same := readonly_field inv.modulusValid 40 (by change 40 + 32 ≤ 72; decide)
      (fun p h => (outerX p (fun b => inv.stackModulus p ⟨b,h⟩)).trans
        (start.outside p (fun b => inv.stackModulus p ⟨b,h⟩)))
    exact same.trans inv.oneValue
  have finalY : ValueAt t.mem (coordinate inv.cpu 1).base = 0x1000003d1 := by
    rw [memT]
    exact (sameCoord 1 (fun p h => frameZ p (fun b => coordinate_apart inv 2 1 (by decide) p ⟨b,h⟩))).trans oneY
  have point := (coordinates finalX finalY zeroZ).trans infinity_representation
  have processed : scalarAt inv.cpu / 2 ^ 256 = 0 :=
    Nat.div_eq_of_lt ((Crypto.P256.ModAdd.RISCV64.readLimbs inv.cpu.mem (scalar inv.cpu).base).value_lt)
  have seed := ((runX.append runY).append runZ).append runT
  have entry := capture.append seed
  have scalarReady : Readable t.mem (scalar inv.cpu) :=
    ⟨inv.scalarRead.extent, inv.scalarRead.aligned, fun p h => Replay.read_byte entry (inv.scalarRead.bytes p h)⟩
  have outputReady : Writable t.mem (destination inv.cpu) :=
    ⟨inv.outputWrite.extent, inv.outputWrite.aligned, fun p h => Replay.write_byte entry (inv.outputWrite.bytes p h)⟩
  have first : RoundState inv t 256 := by
    refine ⟨?_, (sameRegs 2 (by decide) (by decide)).trans start.stack,
      (sameRegs 9 (by decide) (by decide)).trans start.output,
      (sameRegs 18 (by decide) (by decide)).trans start.scalar, ?_, memReady, scalarReady, outputReady, ?_, ?_,
      Reduced.congr (local_valid (stack_valid inv) _) rfl baseStable capturedBase.1,
      (point_agree (local_valid (stack_valid inv) _) rfl baseStable).trans capturedBase.2,
      ?_, ?_, fun p h => (stable p (fun bad => h (local_inside (stack_valid inv) _ p bad))).trans (start.outside p h)⟩
    · rw [ht, start_counter_effect]
      change z.pc + 4#64 = _
      rw [pcZ, BitVec.add_assoc]
      rfl
    · rw [ht, start_counter_effect]
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
    · rw [coordinate_base] at finalX
      change ValueAt t.mem (coreSP inv.cpu + 0#64) = 0 at finalX
      rw [BitVec.add_zero] at finalX
      rw [coordinate_base] at finalY zeroZ
      rw [accumulator_base]
      exact ⟨finalX ▸ (by decide +kernel : 0 < prime), finalY ▸ (by decide +kernel : 0x1000003d1 < prime),
        zeroZ ▸ (by decide +kernel : 0 < prime)⟩
    · rw [point, processed]
      exact Accumulates.initial _
    · intro r hr
      have a : r ≠ 19#5 := by rcases hr with h | h <;> rw [h] <;> decide
      have b : r ≠ 5#5 := by rcases hr with h | h <;> rw [h] <;> decide
      exact (sameRegs r a b).trans (start.platform r hr)
    · intro p h
      exact (stable p (fun bad => local_apart_spill inv .accumulator p ⟨bad,h⟩)).trans
        (start.frame p (fun bad => local_apart_spill inv .base p ⟨bad,h⟩))
  exact ⟨seed, first⟩

theorem seed_replay {base : Addr} (inv : Invocation base) :
    Replay (familyAt base) inv.cpu (entryEvents inv.cpu) (seededAt (capturedAt inv.cpu)) ∧
      RoundState inv (seededAt (capturedAt inv.cpu)) 256 := by
  obtain ⟨capture, start⟩ := capture_replay inv
  obtain ⟨seed, first⟩ := seed_replay_steps (x := seededX _) (y := seededY _) (z := seededZ _) (t := seededAt _)
    capture start rfl rfl rfl rfl
  exact ⟨capture.append seed, first⟩

end Discv5.Imported.Secp256k1PointMul.RISCV64
