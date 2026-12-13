import ImportedProofs.Secp256k1PointMul.ARM64.Shared
import ImportedProofs.Secp256k1PointAdd.ARM64.Entry

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code writeWords_canRead writeWords_outside decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def setup : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 288 false, mov .x19 .x0, mov .x20 .x1,
    .adr false .x28 0xd20]

def openedState (s : Arm64.State) := runDecoded setup (enteredState s 96)

theorem spill_valid {s : Arm64.State} (valid : (stack s).Valid) : (spill s).Valid :=
  regionSlice_valid _ _ _ valid (by change 832 + 96 ≤ 928; decide)

theorem spill_inside {s : Arm64.State} (valid : (stack s).Valid) (p : Word) :
    (spill s).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ valid (by change 832 + 96 ≤ 928; decide) p

theorem spill_base (s : Arm64.State) : (spill s).base = s.sp - 96#64 := by
  change s.sp - 928#64 + 832#64 = s.sp - 96#64
  bv_omega

def SpillIntact (original : Arm64.State) (current : Arm64.Memory) : Prop :=
  ∀ p, (spill original).Contains p → current.cells p = (frameMem original 96).cells p

structure EntryState {base : Word} (inv : Invocation base) (s : Arm64.State) (pc : Word) : Prop where
  active : Active inv s
  pcAt : s.pc = pc
  srcAt : s.readReg64 .x2 = (source inv.cpu).base
  outAt : s.readReg64 .x19 = (destination inv.cpu).base
  scalarAt : s.readReg64 .x20 = (scalar inv.cpu).base
  modAt : s.readReg64 .x28 = (modulus base).base
  platform : s.readReg64 .x18 = inv.cpu.readReg64 .x18
  spilled : SpillIntact inv.cpu s.mem

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem opened_registers (s : Arm64.State) (aligned : s.spAligned = true) :
    let t := openedState s
    t.mem = frameMem s 96 ∧ t.pc = s.pc + 44#64 ∧ t.status = s.status ∧
    t.sp = coreSP s ∧ t.readReg64 .x2 = (source s).base ∧
    t.readReg64 .x19 = (destination s).base ∧ t.readReg64 .x20 = (scalar s).base ∧
    t.readReg64 .x28 = (modulus s.pc).base := by
  have spOK := Secp256k1PointAdd.ARM64.stack_alignment s aligned
  have sub : (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~288#64) true).1 = coreSP s := by
    rw [addWithCarry64_sub]
    change s.sp - 96#64 - 288#64 = s.sp - 384#64
    bv_omega
  simp (config := {decide := true}) [openedState, setup, enteredState, mov, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x28, Arm64.Reg.x29, spOK, source, scalar, destination, modulus,
    modulusOffset, BitVec.add_assoc]
  exact sub

theorem open_checked : checkStraightLine program 0 (saveCode 96 ++ setup) = true := by decide +kernel

attribute [local irreducible] runDecoded

theorem open_invocation {base : Word} (inv : Invocation base) :
    LinkedExecution (images base) inv.cpu (decodedEvents (saveCode 96 ++ setup) inv.cpu)
      (openedState inv.cpu) ∧ EntryState inv (openedState inv.cpu) (base + 44#64) := by
  let s := inv.cpu
  have writes (i : Fin 12) : s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← spill_base]
    exact caller_region_write _ _ (spill_valid inv.stackValid)
      (fun p hp => inv.stackWrite p (spill_inside inv.stackValid p hp)) _ _ (by
        have := i.isLt
        change 8 * i.val + 8 ≤ 96
        omega)
  have model : runDecoded (saveCode 96 ++ setup) s = openedState s := by
    rw [run_append]
    exact congrArg (runDecoded setup)
      (enter_code s 96#64 inv.stackAligned (Secp256k1PointAdd.ARM64.stack_alignment _ inv.stackAligned) writes)
  obtain ⟨memory, atPC, status, sp, sourceAt, outAt, scAt, mp⟩ := opened_registers s inv.stackAligned
  have live := status.trans inv.live
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using inv.pc
  have path := wrapper_fragment open_checked pc inv.loaded (model.symm ▸ live)
  rw [model] at path
  refine ⟨path, ⟨⟨live, sp, loaded_after path inv.loaded, ?_, ?_, path.keeps_permissions⟩,
    atPC.trans (by rw [inv.pc]), sourceAt, outAt, scAt, mp.trans (by rw [inv.pc]), ?_, ?_⟩⟩
  · intro p outside
    rw [memory]
    apply writeWords_outside
    change 96 ≤ (p - (s.sp - 96#64)).toNat
    rw [← spill_base]
    exact caller_outside_delta _ (spill_valid inv.stackValid) p
      (fun hp => outside (spill_inside inv.stackValid _ hp))
  · intro p n can
    rw [memory]
    exact writeWords_canRead _ _ _ _ _ _ can
  · rw [← model]
    exact (decoded_register_frame Secp256k1PointAdd.ARM64.keepPlatform (saveCode 96 ++ setup) s (by decide +kernel)).regs 18 rfl
  · intro p _
    rw [memory]

open Secp256k1PointAdd (Slot)
open Secp256k1PointAdd.ARM64 (CopyDirection CopyEffect copy32 copy_effect read_block write_block)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)

inductive Coordinate where
  | x | y | z
  deriving DecidableEq

def Coordinate.sourceSlot : Coordinate → Slot
  | .x => .x1
  | .y => .y1
  | .z => .z1

def Coordinate.baseSlot : Coordinate → Slot
  | .x => .t0
  | .y => .t1
  | .z => .t2

def Coordinate.offset (c : Coordinate) : Nat := c.sourceSlot.offset

def Coordinate.capture (c : Coordinate) : List Arm64.Instr :=
  copy32 .x2 .sp c.offset c.baseSlot.offset

def Coordinate.region (c : Coordinate) (s : Arm64.State) : Region :=
  regionSlice (localRegion s .base) c.offset 32

theorem Coordinate.fits (c : Coordinate) : c.offset + 32 ≤ 96 := by cases c <;> decide

theorem Coordinate.base_offset (c : Coordinate) : c.baseSlot.offset = 192 + c.offset := by
  cases c <;> rfl

theorem Coordinate.region_base (c : Coordinate) (s : Arm64.State) :
    (c.region s).base = coreSP s + BitVec.ofNat 64 c.baseSlot.offset := by
  change (localRegion s .base).base + BitVec.ofNat 64 c.offset = _
  rw [local_base, BitVec.add_assoc, ← BitVec.ofNat_add, c.base_offset]
  rfl

theorem Coordinate.inside {s : Arm64.State} (valid : (stack s).Valid) (c : Coordinate) (p : Word) :
    (c.region s).Contains p → (localRegion s .base).Contains p :=
  regionSlice_inside _ _ _ (local_valid valid _) c.fits p

theorem Coordinate.valid {s : Arm64.State} (h : (stack s).Valid) (c : Coordinate) :
    (c.region s).Valid :=
  regionSlice_valid _ _ _ (local_valid h _) c.fits

theorem Coordinate.apart_spill {s : Arm64.State} (h : (stack s).Valid) (c : Coordinate) :
    (c.region s).Disjoint (spill s) := by
  intro p both
  exact Crypto.HMACSHA256.regionSlices_disjoint (stack s) 736 96 832 96 h
    (by decide) (by change 832 + 96 ≤ 928; decide) p ⟨c.inside h p both.1, both.2⟩

private theorem capture_preserves (c : Coordinate) :
    c.capture.all (Crypto.AES128CTR.ARM64.preservesRegisters (fun r => r == 18 || r == 20)) = true := by
  cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem capture_one {base : Word} (inv : Invocation base) {s : Arm64.State} {off : Nat}
    (state : EntryState inv s (base + BitVec.ofNat 64 off)) (c : Coordinate)
    (code : checkStraightLine program off c.capture = true) :
    let out := runDecoded c.capture s
    LinkedExecution (images base) s (decodedEvents c.capture s) out ∧
      EntryState inv out (base + BitVec.ofNat 64 (off + 24)) ∧
      readLimbs out.mem (c.region inv.cpu).base =
        readLimbs inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 c.offset) ∧
      (∀ p, ¬(c.region inv.cpu).Contains p → out.mem.cells p = s.mem.cells p) := by
  let out := runDecoded c.capture s
  have rd : ReadBlock s.mem (s.readReg64 .x2 + BitVec.ofNat 64 c.offset) := by
    rw [state.srcAt]
    exact read_block inv.sourceValid (state.active.read inv.sourceRead) _ c.fits
  have wr : WriteBlock s.mem (s.readReg64 .sp + BitVec.ofNat 64 c.baseSlot.offset) := by
    change WriteBlock s.mem (s.sp + _)
    rw [state.active.stackAt, ← c.region_base]
    change WriteBlock s.mem ((localRegion inv.cpu .base).base + BitVec.ofNat 64 c.offset)
    exact write_block (local_valid inv.stackValid _)
      (state.active.write (fun p hp => inv.stackWrite p (local_inside inv.stackValid _ _ hp))) _ c.fits
  have effect : CopyEffect s out (s.readReg64 .x2 + BitVec.ofNat 64 c.offset)
      (s.readReg64 .sp + BitVec.ofNat 64 c.baseSlot.offset) :=
    copy_effect .second c.sourceSlot c.baseSlot s rd wr
  have wrote : out.mem = writeLimbs s.mem (c.region inv.cpu).base
      (readLimbs s.mem ((source inv.cpu).base + BitVec.ofNat 64 c.offset)) := by
    rw [effect.memory, state.srcAt, c.region_base, ← state.active.stackAt]
    rfl
  have frame (p : Word) (away : ¬ (c.region inv.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [wrote]
    exact cells_preserved _ _ _ _ (by rfl) (c.valid inv.stackValid) away
  have live := effect.live.trans state.active.live
  have path := wrapper_fragment code state.pcAt state.active.loaded live
  have regs := decoded_register_frame _ c.capture s (capture_preserves c)
  refine ⟨path, ⟨state.active.advance path live effect.stack (fun p away =>
    frame p (fun hp => away (local_inside inv.stackValid _ _ (c.inside inv.stackValid p hp)))),
    ?_, effect.second.trans state.srcAt, effect.result.trans state.outAt, ?_,
    effect.modulus.trans state.modAt, ?_, ?_⟩, ?_, frame⟩
  · change out.pc = _
    rw [effect.pc, state.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact (regs.regs 20 rfl).trans state.scalarAt
  · exact (regs.regs 18 rfl).trans state.platform
  · intro p intact
    exact (frame p (fun hp => c.apart_spill inv.stackValid p ⟨hp, intact⟩)).trans (state.spilled p intact)
  · rw [wrote, limbs_written]
    exact Secp256k1PointAdd.ARM64.read_limbs_eq _ inv.sourceValid _ c.fits
      (fun p hp => state.active.readonly p (fun hs => inv.stackSource p ⟨hs, hp⟩))

theorem Coordinate.apart {s : Arm64.State} (h : (stack s).Valid) {c d : Coordinate}
    (distinct : c ≠ d) : (c.region s).Disjoint (d.region s) := by
  have order : c.offset + 32 ≤ d.offset ∨ d.offset + 32 ≤ c.offset := by
    cases c <;> cases d <;> first | contradiction | decide
  rcases order with early | late
  · exact Crypto.HMACSHA256.regionSlices_disjoint (localRegion s .base) c.offset 32 d.offset 32
      (local_valid h _) early d.fits
  · have rev := Crypto.HMACSHA256.regionSlices_disjoint (localRegion s .base) d.offset 32 c.offset 32
      (local_valid h _) late c.fits
    exact fun p both => rev p both.symm

theorem Coordinate.keep {s : Arm64.State} (h : (stack s).Valid) {c d : Coordinate}
    (apart : c ≠ d) {m n : Arm64.Memory}
    (frame : ∀ p, ¬(d.region s).Contains p → m.cells p = n.cells p) :
    readLimbs m (c.region s).base = readLimbs n (c.region s).base := by
  have eq := Secp256k1PointAdd.ARM64.read_limbs_eq (c.region s) (c.valid h) 0 (by change 0 + 32 ≤ 32; decide)
    (fun p hp => frame p (fun hd => c.apart h apart p ⟨hp, hd⟩))
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using eq

def captureEntry : List Arm64.Instr :=
  (saveCode 96 ++ setup) ++ Coordinate.x.capture ++ Coordinate.y.capture ++ Coordinate.z.capture

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem capture_base {base : Word} (inv : Invocation base) :
    let out := runDecoded captureEntry inv.cpu
    LinkedExecution (images base) inv.cpu (decodedEvents captureEntry inv.cpu) out ∧
      EntryState inv out (base + 116#64) ∧
      (∀ c : Coordinate, readLimbs out.mem (c.region inv.cpu).base =
        readLimbs inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 c.offset)) := by
  obtain ⟨opener, opened⟩ := open_invocation inv
  obtain ⟨xr, xs, xv, _⟩ := capture_one inv opened .x (by decide +kernel)
  obtain ⟨yr, ys, yv, yf⟩ := capture_one inv xs .y (by decide +kernel)
  obtain ⟨zr, zs, zv, zf⟩ := capture_one inv ys .z (by decide +kernel)
  have wd (i : Fin 12) : inv.cpu.mem.canWrite
      (inv.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← spill_base]
    exact caller_region_write _ _ (spill_valid inv.stackValid)
      (fun p hp => inv.stackWrite p (spill_inside inv.stackValid p hp)) _ _ (by
        have := i.isLt
        change 8 * i.val + 8 ≤ 96
        omega)
  have model : runDecoded (saveCode 96 ++ setup) inv.cpu = openedState inv.cpu := by
    rw [run_append]
    exact congrArg (runDecoded setup) (enter_code inv.cpu 96 inv.stackAligned
      (Secp256k1PointAdd.ARM64.stack_alignment _ inv.stackAligned) wd)
  dsimp only
  simp only [captureEntry, run_append, Crypto.HMACSHA256.ARM64.decodedEvents_append, model]
  refine ⟨?_, zs, ?_⟩
  · simpa only [Crypto.HMACSHA256.ARM64.decodedEvents_append] using ((opener.append xr).append yr).append zr
  ·
    intro c
    cases c
    · exact (Coordinate.keep inv.stackValid (by decide : Coordinate.x ≠ .z) zf).trans
        ((Coordinate.keep inv.stackValid (by decide : Coordinate.x ≠ .y) yf).trans xv)
    · exact (Coordinate.keep inv.stackValid (by decide : Coordinate.y ≠ .z) zf).trans yv
    · exact zv

end Discv5.Imported.Secp256k1PointMul.ARM64
