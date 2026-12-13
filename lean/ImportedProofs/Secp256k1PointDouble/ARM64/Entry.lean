import ImportedProofs.Secp256k1PointDouble.ARM64.Body
import ImportedProofs.Secp256k1PointDouble.ARM64.Copy

namespace Discv5.Imported.Secp256k1PointDouble.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code savedRegister writeWords_canRead writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.AES128CTR.ARM64 (decoded_register_frame preservesRegisters)

def setup : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 288 false, mov .x19 .x0,
   .adr false .x28 0x7f4, .adr false .x27 0x900]

def openedState (s : Arm64.State) := runDecoded setup (enteredState s 96)

def captureCode (slot : Slot) := copy32 .x1 .sp slot.offset slot.offset

theorem entry_parts : entry = saveCode 96 ++ setup ++ captureCode .x ++ captureCode .y ++ captureCode .z := rfl

theorem spill_base (s : Arm64.State) : (spillRegion s).base = s.sp - 96#64 := by
  change s.sp - 384#64 + 288#64 = s.sp - 96#64
  bv_omega

theorem subtract_aligned (sp delta : Word) (aligned : sp &&& 15#64 = 0#64)
    (multiple : delta.toNat % 16 = 0) : (sp - delta) &&& 15#64 = 0#64 := by
  have low := congrArg BitVec.toNat aligned
  simp only [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod] at low
  apply Crypto.P256.ModPow.ARM64.mask_aligned
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  have bound := delta.isLt
  change sp.toNat % 16 = 0 at low
  omega

theorem stack_alignment (s : Arm64.State) (aligned : s.spAligned = true) :
    (s.sp - 96#64) &&& 15#64 = 0#64 :=
  subtract_aligned _ _ (beq_iff_eq.mp aligned) (by decide)

theorem slot_apart_spill {s : Arm64.State} (valid : (stack s).Valid) (slot : Slot) :
    (slotRegion s slot).Disjoint (spillRegion s) := by
  have offset (k : Nat) (fits : k < 384) :
      ((stack s).base + BitVec.ofNat 64 k).toNat = (stack s).base.toNat + k := by
    change (stack s).base.toNat + 384 ≤ 2 ^ 64 at valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  intro p h
  have fits := slot_fit slot
  change (((stack s).base + BitVec.ofNat 64 slot.offset).toNat ≤ p.toNat ∧
    p.toNat < ((stack s).base + BitVec.ofNat 64 slot.offset).toNat + 32) ∧
    (((stack s).base + 288#64).toNat ≤ p.toNat ∧
    p.toNat < ((stack s).base + 288#64).toNat + 96) at h
  rw [offset _ (by omega), show 288#64 = BitVec.ofNat 64 288 by rfl, offset _ (by decide)] at h
  omega

def SpillIntact (original : Arm64.State) (current : Arm64.Memory) : Prop :=
  ∀ p, (spillRegion original).Contains p → current.cells p = (frameMem original 96).cells p

structure CaptureState {base : Word} (inv : Invocation base) (s : Arm64.State) (pc : Word) where
  body : BodyState inv s pc
  sourceAt : s.readReg64 .x1 = (source inv.cpu).base
  spilled : SpillIntact inv.cpu s.mem

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem opened_registers (s : Arm64.State) (aligned : s.spAligned = true) :
    let t := openedState s
    t.mem = frameMem s 96 ∧ t.pc = s.pc + 44#64 ∧ t.status = s.status ∧
    t.sp = (stack s).base ∧ t.readReg64 .x1 = (source s).base ∧
    t.readReg64 .x19 = (destination s).base ∧
    t.readReg64 .x28 = (modulus s.pc).base ∧ t.readReg64 .x27 = (b3 s.pc).base := by
  have spOK := stack_alignment s aligned
  have sub : (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~288#64) true).1 = (stack s).base := by
    rw [addWithCarry64_sub]
    change s.sp - 96#64 - 288#64 = s.sp - 384#64
    bv_omega
  simp (config := {decide := true}) [openedState, setup, enteredState, mov, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19,
    Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29,
    spOK,
    source, destination, modulus, b3, modulusOffset, b3Offset, BitVec.add_assoc]
  exact sub

theorem open_checked : checkStraightLine program 0 (saveCode 96 ++ setup) = true := by decide +kernel

attribute [local irreducible] runDecoded

theorem open_invocation {base : Word} (inv : Invocation base) :
    LinkedExecution (images base) inv.cpu
      (Crypto.HMACSHA256.ARM64.decodedEvents (saveCode 96 ++ setup) inv.cpu) (openedState inv.cpu) ∧
      CaptureState inv (openedState inv.cpu) (base + 44#64) := by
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
    exact congrArg (runDecoded setup) (enter_code s 96#64 inv.aligned (stack_alignment _ inv.aligned) writes)
  obtain ⟨memory, atPC, status, sp, inputAt, outputAt, mp, bp⟩ := opened_registers s inv.aligned
  have live := status.trans inv.live
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using inv.pc
  have path := linked_fragment open_checked pc (inv.loaded .wrapper) (model.symm ▸ live)
  rw [model] at path
  refine ⟨path, ⟨⟨atPC.trans (by rw [inv.pc]), live, sp, outputAt, mp.trans (by rw [inv.pc]),
    bp.trans (by rw [inv.pc]), ?_, fun i => path.keeps_code (inv.loaded i), path.keeps_permissions, ?_, ?_⟩,
    inputAt, ?_⟩⟩
  · rw [← model]
    exact decoded_register_frame keepPlatform _ _ (by decide +kernel)
  · intro p n can
    rw [memory]
    exact writeWords_canRead _ _ _ _ _ _ can
  · intro p outside
    rw [memory]
    apply writeWords_outside
    change 96 ≤ (p - (s.sp - 96#64)).toNat
    rw [← spill_base]
    exact caller_outside_delta _ (spill_valid inv.stackValid) p
      (fun hp => outside (spill_inside inv.stackValid _ hp))
  · intro p _
    rw [memory]

theorem capture_one {base : Word} (inv : Invocation base) {s : Arm64.State} {off : Nat}
    (state : CaptureState inv s (base + BitVec.ofNat 64 off)) (slot : Slot)
    (fits : slot.offset + 32 ≤ 96)
    (code : checkStraightLine program off (captureCode slot) = true) :
    let out := runDecoded (captureCode slot) s
    LinkedExecution (images base) s (Crypto.HMACSHA256.ARM64.decodedEvents (captureCode slot) s) out ∧
      CaptureState inv out (base + BitVec.ofNat 64 (off + 24)) ∧
      readLimbs out.mem (slotRegion inv.cpu slot).base =
        readLimbs inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 slot.offset) ∧
      (∀ i, i ≠ slot → readLimbs out.mem (slotRegion inv.cpu i).base =
        readLimbs s.mem (slotRegion inv.cpu i).base) := by
  let out := runDecoded (captureCode slot) s
  have rd := read_block inv.inputValid
    (fun p hp => state.body.readable _ _ (inv.inputRead p hp)) slot.offset fits
  have wr : Crypto.P256.ModAdd.ARM64.WriteBlock s.mem
      ((stack inv.cpu).base + BitVec.ofNat 64 slot.offset) := write_block inv.stackValid
    (fun p hp => (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, state.body.perms] using inv.stackWrite p hp))
    slot.offset (Nat.le_trans (slot_fit slot) (by change 288 ≤ 384; decide))
  have alignedPtr : s.readReg64 .sp = (stack inv.cpu).base := state.body.stackAt
  have eff := copy_effect .capture slot slot s (state.sourceAt.symm ▸ rd) (alignedPtr.symm ▸ wr)
  have live := eff.live.trans state.body.live
  have path := linked_fragment code state.body.pcAt (state.body.loaded .wrapper) live
  have wrote : out.mem = writeLimbs s.mem (slotRegion inv.cpu slot).base
      (readLimbs s.mem ((source inv.cpu).base + BitVec.ofNat 64 slot.offset)) := by
    simpa only [CopyDirection.src, CopyDirection.dst, state.sourceAt, alignedPtr, slotRegion, regionSlice] using
      (show out.mem = _ from eff.memory)
  have frame (p : Word) (away : ¬ (slotRegion inv.cpu slot).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [wrote]
    exact cells_preserved _ _ _ _ (by rfl) (slot_valid inv.stackValid _) away
  refine ⟨path, ⟨⟨?_, live, eff.stack.trans state.body.stackAt, eff.result.trans state.body.destinationAt,
    eff.modulus.trans state.body.modulusAt, eff.b3.trans state.body.b3At,
    state.body.platform.trans (decoded_register_frame keepPlatform _ _ (by rfl)),
    fun i => path.keeps_code (state.body.loaded i), fun p => (path.keeps_permissions p).trans (state.body.perms p),
    fun p n read => wrote.symm ▸ writeWords_canRead _ _ _ _ _ _ (state.body.readable p n read),
    fun p away => (frame p (fun hp => away (slot_inside inv.stackValid _ _ hp))).trans (state.body.readonly p away)⟩,
    eff.input.trans state.sourceAt, ?_⟩, ?_, ?_⟩
  · change out.pc = _
    have next : out.pc = s.pc + 24#64 := eff.pc
    rw [next, state.body.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro p saved
    exact (frame p (fun hit => slot_apart_spill inv.stackValid slot p ⟨hit, saved⟩)).trans (state.spilled p saved)
  · rw [wrote, limbs_written]
    exact read_limbs_eq _ inv.inputValid _ fits
      (fun p hp => state.body.readonly p (fun hs => inv.stackInput _ ⟨hs, hp⟩))
  · intro i apart
    rw [wrote, other_limbs inv.stackValid (Ne.symm apart)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem enter {base : Word} (inv : Invocation base) :
    let state := runDecoded entry inv.cpu
    let events := Crypto.HMACSHA256.ARM64.decodedEvents entry inv.cpu
    LinkedExecution (images base) inv.cpu events state ∧ events.length = 29 ∧
      CaptureState inv state (base + 116#64) ∧
      LocalView inv.cpu state.mem (initialMap (pointAt inv.cpu.mem (source inv.cpu).base)) := by
  obtain ⟨opened, captured⟩ := open_invocation inv
  obtain ⟨x, sx, vx, _⟩ := capture_one inv captured .x (by decide) (by decide +kernel)
  obtain ⟨y, sy, vy, yKeeps⟩ := capture_one inv sx .y (by decide) (by decide +kernel)
  obtain ⟨z, sz, vz, zKeeps⟩ := capture_one inv sy .z (by decide) (by decide +kernel)
  have wd (i : Fin 12) : inv.cpu.mem.canWrite
      (inv.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← spill_base]
    exact caller_region_write _ _ (spill_valid inv.stackValid)
      (fun p hp => inv.stackWrite p (spill_inside inv.stackValid p hp)) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have model : runDecoded (saveCode 96 ++ setup) inv.cpu = openedState inv.cpu := by
    rw [run_append]
    exact congrArg (runDecoded setup) (enter_code inv.cpu 96 inv.aligned (stack_alignment _ inv.aligned) wd)
  let opener := saveCode 96 ++ setup
  let full := opener ++ captureCode .x ++ captureCode .y ++ captureCode .z
  have model' : runDecoded opener inv.cpu = openedState inv.cpu := model
  dsimp only
  rw [show entry = full from rfl]
  change LinkedExecution (images base) inv.cpu (Crypto.HMACSHA256.ARM64.decodedEvents
      (opener ++ captureCode .x ++ captureCode .y ++ captureCode .z) inv.cpu)
      (runDecoded (opener ++ captureCode .x ++ captureCode .y ++ captureCode .z) inv.cpu) ∧ _
  simp (config := {zeta := false}) only [full, Crypto.HMACSHA256.ARM64.decodedEvents_append, run_append, model']
  have combined := ((opened.append x).append y).append z
  refine ⟨combined, ?_, sz, ?_⟩
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  · intro slot v stored
    cases slot <;> simp only [initialMap, Option.some.injEq] at stored
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [zKeeps .x (by decide), yKeeps .x (by decide), vx]
      change ValueAt inv.cpu.mem ((source inv.cpu).base + 0#64) < prime ∧ _
      rw [BitVec.add_zero]
      exact ⟨inv.xReduced, by simp [Slot.offset]⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [zKeeps .y (by decide), vy]
      exact ⟨inv.yReduced, rfl⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [vz]
      exact ⟨inv.zReduced, rfl⟩
    all_goals contradiction

end Discv5.Imported.Secp256k1PointDouble.ARM64
