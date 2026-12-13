import ImportedProofs.Secp256k1PointAdd.ARM64.Body
import ImportedProofs.Secp256k1PointAdd.ARM64.Copy

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (prime montgomeryPoint)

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
  [.addSubImm .W64 .SUB .sp .sp 448 false, mov .x19 .x0,
   .adr false .x28 0xbb4, .adr false .x27 0xcc0]

def openedState (s : Arm64.State) := runDecoded setup (enteredState s 96)

def captureCode (input : Input) (fromSlot toSlot : Slot) :=
  copy32 input.register .sp fromSlot.offset toSlot.offset

def Input.captureDirection : Input → CopyDirection
  | .first => .first
  | .second => .second

theorem Input.capture_src (input : Input) : input.captureDirection.src = input.register := by
  cases input <;> rfl

theorem Input.capture_dst (input : Input) : input.captureDirection.dst = .sp := by
  cases input <;> rfl

theorem entry_parts : entry = saveCode 96 ++ setup ++
    captureCode .first .x1 .x1 ++ captureCode .first .y1 .y1 ++ captureCode .first .z1 .z1 ++
    captureCode .second .x1 .x2 ++ captureCode .second .y1 .y2 ++ captureCode .second .z1 .z2 := rfl

theorem spill_base (s : Arm64.State) : (spillRegion s).base = s.sp - 96#64 := by
  change s.sp - 544#64 + 448#64 = s.sp - 96#64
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
  have offset (k : Nat) (fits : k < 544) :
      ((stack s).base + BitVec.ofNat 64 k).toNat = (stack s).base.toNat + k := by
    change (stack s).base.toNat + 544 ≤ 2 ^ 64 at valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  intro p h
  have fits := slot_fit slot
  change (((stack s).base + BitVec.ofNat 64 slot.offset).toNat ≤ p.toNat ∧
    p.toNat < ((stack s).base + BitVec.ofNat 64 slot.offset).toNat + 32) ∧
    (((stack s).base + 448#64).toNat ≤ p.toNat ∧
    p.toNat < ((stack s).base + 448#64).toNat + 96) at h
  rw [offset _ (by omega), show 448#64 = BitVec.ofNat 64 448 by rfl, offset _ (by decide)] at h
  omega

def SpillIntact (original : Arm64.State) (current : Arm64.Memory) : Prop :=
  ∀ p, (spillRegion original).Contains p → current.cells p = (frameMem original 96).cells p

structure CaptureState {base : Word} (inv : Invocation base) (s : Arm64.State) (pc : Word) where
  body : BodyState inv s pc
  sourceAt : ∀ input, s.readReg64 input.register = (source inv.cpu input).base
  spilled : SpillIntact inv.cpu s.mem

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem opened_registers (s : Arm64.State) (aligned : s.spAligned = true) :
    let t := openedState s
    t.mem = frameMem s 96 ∧ t.pc = s.pc + 44#64 ∧ t.status = s.status ∧
    t.sp = (stack s).base ∧ t.readReg64 .x1 = (source s .first).base ∧
    t.readReg64 .x2 = (source s .second).base ∧
    t.readReg64 .x19 = (destination s).base ∧
    t.readReg64 .x28 = (modulus s.pc).base ∧ t.readReg64 .x27 = (b3 s.pc).base := by
  have spOK := stack_alignment s aligned
  have sub : (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~448#64) true).1 = (stack s).base := by
    rw [addWithCarry64_sub]
    change s.sp - 96#64 - 448#64 = s.sp - 544#64
    bv_omega
  simp (config := {decide := true}) [openedState, setup, enteredState, mov, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19,
    Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29,
    spOK,
    source, Input.register, destination, modulus, b3, modulusOffset, b3Offset, BitVec.add_assoc]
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
  obtain ⟨memory, atPC, status, sp, firstAt, secondAt, outputAt, mp, bp⟩ := opened_registers s inv.aligned
  have live := status.trans inv.live
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using inv.pc
  have path := linked_fragment open_checked pc (inv.loaded .wrapper) (model.symm ▸ live)
  rw [model] at path
  refine ⟨path, ⟨⟨atPC.trans (by rw [inv.pc]), live, sp, outputAt, mp.trans (by rw [inv.pc]),
    bp.trans (by rw [inv.pc]), ?_, fun i => path.keeps_code (inv.loaded i), path.keeps_permissions, ?_, ?_⟩,
    (fun input => by cases input <;> assumption), ?_⟩⟩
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
    (state : CaptureState inv s (base + BitVec.ofNat 64 off)) (input : Input) (fromSlot slot : Slot)
    (fits : fromSlot.offset + 32 ≤ 96)
    (code : checkStraightLine program off (captureCode input fromSlot slot) = true) :
    let out := runDecoded (captureCode input fromSlot slot) s
    LinkedExecution (images base) s (Crypto.HMACSHA256.ARM64.decodedEvents (captureCode input fromSlot slot) s) out ∧
      CaptureState inv out (base + BitVec.ofNat 64 (off + 24)) ∧
      readLimbs out.mem (slotRegion inv.cpu slot).base =
        readLimbs inv.cpu.mem ((source inv.cpu input).base + BitVec.ofNat 64 fromSlot.offset) ∧
      (∀ i, i ≠ slot → readLimbs out.mem (slotRegion inv.cpu i).base =
        readLimbs s.mem (slotRegion inv.cpu i).base) := by
  let out := runDecoded (captureCode input fromSlot slot) s
  have rd := read_block (inv.inputValid input)
    (fun p hp => state.body.readable _ _ (inv.inputRead input p hp)) fromSlot.offset fits
  have wr : Crypto.P256.ModAdd.ARM64.WriteBlock s.mem
      ((stack inv.cpu).base + BitVec.ofNat 64 slot.offset) := write_block inv.stackValid
    (fun p hp => (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, state.body.perms] using inv.stackWrite p hp))
    slot.offset (Nat.le_trans (slot_fit slot) (by change 448 ≤ 544; decide))
  have alignedPtr : s.readReg64 .sp = (stack inv.cpu).base := state.body.stackAt
  have checkedRead : Crypto.P256.ModAdd.ARM64.ReadBlock s.mem
      (s.readReg64 input.captureDirection.src + BitVec.ofNat 64 fromSlot.offset) := by
    rw [input.capture_src, state.sourceAt input]
    exact rd
  have checkedWrite : Crypto.P256.ModAdd.ARM64.WriteBlock s.mem
      (s.readReg64 input.captureDirection.dst + BitVec.ofNat 64 slot.offset) := by
    rw [input.capture_dst, alignedPtr]
    exact wr
  have eff : CopyEffect s out (s.readReg64 input.register + BitVec.ofNat 64 fromSlot.offset)
      (s.readReg64 .sp + BitVec.ofNat 64 slot.offset) := by
    simpa only [input.capture_src, input.capture_dst] using
      copy_effect input.captureDirection fromSlot slot s checkedRead checkedWrite
  have live := eff.live.trans state.body.live
  have path := linked_fragment code state.body.pcAt (state.body.loaded .wrapper) live
  have wrote : out.mem = writeLimbs s.mem (slotRegion inv.cpu slot).base
      (readLimbs s.mem ((source inv.cpu input).base + BitVec.ofNat 64 fromSlot.offset)) := by
    simpa only [state.sourceAt input, alignedPtr, slotRegion, regionSlice] using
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
    (fun i => by
      cases i with
      | first => exact eff.first.trans (state.sourceAt .first)
      | second => exact eff.second.trans (state.sourceAt .second)), ?_⟩, ?_, ?_⟩
  · change out.pc = _
    have next : out.pc = s.pc + 24#64 := eff.pc
    rw [next, state.body.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro p saved
    exact (frame p (fun hit => slot_apart_spill inv.stackValid slot p ⟨hit, saved⟩)).trans (state.spilled p saved)
  · rw [wrote, limbs_written]
    exact read_limbs_eq _ (inv.inputValid input) _ fits
      (fun p hp => state.body.readonly p (fun hs => inv.stackInput input _ ⟨hs, hp⟩))
  · intro i apart
    rw [wrote, other_limbs inv.stackValid (Ne.symm apart)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem enter {base : Word} (inv : Invocation base) :
    let state := runDecoded entry inv.cpu
    let events := Crypto.HMACSHA256.ARM64.decodedEvents entry inv.cpu
    LinkedExecution (images base) inv.cpu events state ∧ events.length = 47 ∧
      CaptureState inv state (base + 188#64) ∧
      LocalView inv.cpu state.mem (initialMap (pointAt inv.cpu.mem (source inv.cpu .first).base)
        (pointAt inv.cpu.mem (source inv.cpu .second).base)) := by
  obtain ⟨opened, captured⟩ := open_invocation inv
  obtain ⟨x1, sx1, vx1, _⟩ := capture_one inv captured .first .x1 .x1 (by decide) (by decide +kernel)
  obtain ⟨y1, sy1, vy1, y1Keeps⟩ := capture_one inv sx1 .first .y1 .y1 (by decide) (by decide +kernel)
  obtain ⟨z1, sz1, vz1, z1Keeps⟩ := capture_one inv sy1 .first .z1 .z1 (by decide) (by decide +kernel)
  obtain ⟨x2, sx2, vx2, x2Keeps⟩ := capture_one inv sz1 .second .x1 .x2 (by decide) (by decide +kernel)
  obtain ⟨y2, sy2, vy2, y2Keeps⟩ := capture_one inv sx2 .second .y1 .y2 (by decide) (by decide +kernel)
  obtain ⟨z2, sz2, vz2, z2Keeps⟩ := capture_one inv sy2 .second .z1 .z2 (by decide) (by decide +kernel)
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
  let full := opener ++ captureCode .first .x1 .x1 ++
    captureCode .first .y1 .y1 ++
    captureCode .first .z1 .z1 ++
    captureCode .second .x1 .x2 ++
    captureCode .second .y1 .y2 ++
    captureCode .second .z1 .z2
  have model' : runDecoded opener inv.cpu = openedState inv.cpu := model
  dsimp only
  rw [show entry = full from rfl]
  change LinkedExecution (images base) inv.cpu
    (Crypto.HMACSHA256.ARM64.decodedEvents full inv.cpu) (runDecoded full inv.cpu) ∧ _
  simp (config := {zeta := false}) only
    [full, Crypto.HMACSHA256.ARM64.decodedEvents_append, run_append, model']
  have combined := ((((((opened.append x1).append y1).append z1).append x2).append y2).append z2)
  refine ⟨combined, ?_, sz2, ?_⟩
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  · intro slot v stored
    cases slot <;> simp only [initialMap, Option.some.injEq] at stored
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [z2Keeps .x1 (by decide), y2Keeps .x1 (by decide), x2Keeps .x1 (by decide), z1Keeps .x1 (by decide), y1Keeps .x1 (by decide), vx1]
      change ValueAt inv.cpu.mem ((source inv.cpu .first).base + 0#64) < prime ∧ _
      rw [BitVec.add_zero]
      exact ⟨inv.xReduced .first, by simp [Slot.offset]⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [z2Keeps .y1 (by decide), y2Keeps .y1 (by decide), x2Keeps .y1 (by decide), z1Keeps .y1 (by decide), vy1]
      exact ⟨inv.yReduced .first, rfl⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [z2Keeps .z1 (by decide), y2Keeps .z1 (by decide), x2Keeps .z1 (by decide), vz1]
      exact ⟨inv.zReduced .first, rfl⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [z2Keeps .x2 (by decide), y2Keeps .x2 (by decide), vx2]
      change ValueAt inv.cpu.mem ((source inv.cpu .second).base + 0#64) < prime ∧ _
      rw [BitVec.add_zero]
      exact ⟨inv.xReduced .second, by simp [Slot.offset]⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [z2Keeps .y2 (by decide), vy2]
      exact ⟨inv.yReduced .second, rfl⟩
    · subst v
      simp only [slotValue, ValueAt, pointAt, montgomeryPoint]
      rw [vz2]
      exact ⟨inv.zReduced .second, rfl⟩
    all_goals contradiction

end Discv5.Imported.Secp256k1PointAdd.ARM64
