import ImportedProofs.Secp256k1PointMul.ARM64.Shared

namespace Discv5.Imported.Secp256k1PointMul.ARM64

set_option linter.unusedSimpArgs false

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt run_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (address)

def scalarOperand : Arm64.AddrMode := .RegOffset .x20 .x9 .UXTX 3
def scalarPrefix : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x9 .x21 6 63, .ldr .W64 .X64 false .x10 scalarOperand]
def scalarShift : Arm64.Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21
def scalarTail : List Arm64.Instr :=
  [.logicalImm .W64 .AND .x10 .x10 1, .addSubShift .W64 .SUB .x10 .xzr .x10 .LSL 0,
   .moveWide .W64 .MOVZ .x9 0 0, address .x11 .sp 96]
def maskCode : List Arm64.Instr := scalarPrefix ++ [scalarShift] ++ scalarTail

theorem mask_decodes : checkStraightLine program 188 scalarPrefix = true ∧
    decodeAt program 196 = some scalarShift ∧ checkStraightLine program 200 scalarTail = true := by
  decide +kernel

def scalarAddress (s : Arm64.State) (i : Fin 256) : Word :=
  s.readReg64 .x20 + BitVec.ofNat 64 (8 * (i.val / 64))

def limbIndex : Arm64.Instr := .bitfield .W64 .UBFM .x9 .x21 6 63

theorem limb_setup (s : Arm64.State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    (Arm64.evalAddrMode (execute limbIndex s) scalarOperand).1 = scalarAddress s i := by
  have reg : (execute limbIndex s).readReg64 .x9 = s.readReg64 .x21 >>> (6 : Nat) ∧
      (execute limbIndex s).readReg64 .x20 = s.readReg64 .x20 := by
    simp (config := {decide := true}) [limbIndex, execute, Arm64.execInstWithSvc, Arm64.execBitfield,
      Arm64.evalBitfield, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x20, Arm64.Reg.x21]
  change (execute limbIndex s).readReg64 .x20 + ((execute limbIndex s).readReg64 .x9 <<< 3) = _
  rw [reg.1, reg.2, counter, scalarAddress]
  have hi : i.val < 2 ^ 64 := by have := i.isLt; omega
  have hq : 8 * (i.val / 64) < 2 ^ 64 := by have := i.isLt; omega
  apply congrArg (s.readReg64 .x20 + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 20000 in
theorem scalar_prefix_effect (s : Arm64.State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddress s i) 8 = true) :
    let t := runDecoded scalarPrefix s
    t.readReg64 .x10 = s.mem.read64 (scalarAddress s i) ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.status = s.status ∧ t.pc = s.pc + 8 := by
  let q := execute limbIndex s
  have mode : Arm64.evalAddrMode q scalarOperand = (scalarAddress s i, none) :=
    Prod.ext (limb_setup s i counter) rfl
  have rd : q.mem.canRead (scalarAddress s i) 8 = true := read
  have load : execute (.ldr .W64 .X64 false .x10 scalarOperand) q =
      (q.writeReg64 .x10 (q.mem.read64 (scalarAddress s i))).advancePC := by
    have aligned : Arm64.checkAddrSPAligned q scalarOperand = true := rfl
    simp [execute, Arm64.execInstWithSvc, Arm64.execLdr, aligned, mode, rd,
      Arm64.Memory.readSized, Arm64.MemWidth.bytes, Arm64.State.writeReg]
  rw [show runDecoded scalarPrefix s = execute (.ldr .W64 .X64 false .x10 scalarOperand) q from rfl, load]
  simp (config := {decide := true}) [q, limbIndex, execute, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.evalBitfield, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x21, BitVec.add_assoc]

theorem shift_effect (s : Arm64.State) : execute scalarShift s =
    (s.writeReg64 .x10 (s.readReg64 .x10 >>> ((s.readReg64 .x21).toNat % 64))).advancePC := rfl

private theorem mask_of_bit (v : Word) :
    -(v &&& 1#64) = if v.getLsbD 0 then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases v.getLsbD 0 <;> decide +kernel

set_option maxRecDepth 20000 in
set_option linter.unusedSimpArgs false in
theorem scalar_tail_effect (s : Arm64.State) :
    let t := runDecoded scalarTail s
    t.readReg64 .x10 = (if (s.readReg64 .x10).getLsbD 0 then -1#64 else 0#64) ∧
      t.readReg64 .x9 = 0 ∧ t.readReg64 .x11 = s.sp + 96 ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧ t.sp = s.sp ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + 16 := by
  simp (config := {decide := true}) [scalarTail, runDecoded, address, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x21, Arm64.Reg.xzr, BitVec.add_assoc,
    addWithCarry64_sub, addWithCarry64_add]
  exact mask_of_bit _

private theorem shift_registers (s : Arm64.State) :
    let t := execute scalarShift s
    t.readReg64 .x10 = s.readReg64 .x10 >>> ((s.readReg64 .x21).toNat % 64) ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.status = s.status ∧ t.pc = s.pc + 4 := by
  rw [shift_effect]
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

def maskEvents (s : Arm64.State) : List InstructionObservation :=
  let p := runDecoded scalarPrefix s
  let q := execute scalarShift p
  Crypto.HMACSHA256.ARM64.decodedEvents scalarPrefix s ++ [instructionObservation scalarShift p] ++
    Crypto.HMACSHA256.ARM64.decodedEvents scalarTail q

structure MaskEffect (s t : Arm64.State) (i : Fin 256) (scalar : Nat) : Prop where
  mask : t.readReg64 .x10 = (if scalar.testBit i.val then -1#64 else 0#64)
  cursor : t.readReg64 .x9 = 0
  candidate : t.readReg64 .x11 = s.sp + 96
  counter : t.readReg64 .x21 = s.readReg64 .x21
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem execute_mask {base : Word} {s : Arm64.State} (inv : Invocation base)
    (active : Active inv s) (pc : s.pc = base + 188) (i : Fin 256)
    (sc : s.readReg64 .x20 = (scalar inv.cpu).base)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (limb : s.mem.read64 (scalarAddress s i) = scalarLimb (scalarAt inv.cpu) (i.val / 64)) :
    let t := runDecoded maskCode s
    MaskEffect s t i (scalarAt inv.cpu) ∧
      LinkedExecution (images base) s (maskEvents s) t ∧ (maskEvents s).length = 7 := by
  have read : s.mem.canRead (scalarAddress s i) 8 = true := by
    rw [scalarAddress, sc]
    exact caller_region_read _ _ inv.scalarValid (active.read inv.scalarRead) _ _
      (scalar_limb_fits i)
  let p := runDecoded scalarPrefix s
  let q := execute scalarShift p
  let t := runDecoded scalarTail q
  obtain ⟨w, ip, sp, mem, st, pp⟩ := scalar_prefix_effect s i counter read
  obtain ⟨v, iq, sq, mq, lq, pq⟩ := shift_registers p
  obtain ⟨m, cur, cand, it, ss, mt, lt, pt⟩ := scalar_tail_effect q
  have eqT : runDecoded maskCode s = t := by
    simp only [maskCode, run_append]
    rfl
  have shiftPC : p.pc = base + 196 := by rw [pp, pc, BitVec.add_assoc]; rfl
  have tailPC : q.pc = base + 200 := by rw [pq, shiftPC, BitVec.add_assoc]; rfl
  have pLive := st.trans active.live
  have qLive := lq.trans pLive
  have tLive := lt.trans qLive
  have first := wrapper_fragment mask_decodes.1 pc active.loaded pLive
  have shift := wrapper_step shiftPC (by decide : 196 < 2 ^ 64) mask_decodes.2.1
    (.pure (PureOperation.variableShiftRight64 .x10 .x10 .x21))
    (mem.symm ▸ active.loaded) pLive qLive
  have tail := wrapper_fragment mask_decodes.2.2 tailPC ((mq.trans mem).symm ▸ active.loaded) tLive
  dsimp only
  rw [eqT]
  refine ⟨⟨?_, cur, cand.trans (congrArg (· + 96) (sq.trans sp)), it.trans (iq.trans ip),
    ss.trans (sq.trans sp), mt.trans (mq.trans mem), lt.trans (lq.trans st), ?_⟩,
    (first.append shift).append tail, ?_⟩
  · have hi : i.val < 2 ^ 64 := by have := i.isLt; omega
    rw [show t.readReg64 .x10 = _ from m, v, w, limb, ip, counter, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi, BitVec.getLsbD_ushiftRight, Nat.add_zero, loaded_scalar_bit]
  · rw [show t.pc = _ from pt, pq, pp, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · simp only [maskEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl

private theorem limb_value (w : Words) (i : Fin 4) :
    scalarLimb w.value i.val = (match i.val with
      | 0 => w.low | 1 => w.midLow | 2 => w.midHigh | _ => w.high) := by
  apply BitVec.eq_of_toNat_eq
  have l := w.low.isLt
  have ml := w.midLow.isLt
  have mh := w.midHigh.isLt
  have h := w.high.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases indices with hi | hi | hi | hi <;>
    simp only [scalarLimb, Words.value, Crypto.P256.ModAdd.B, BitVec.toNat_ofNat, hi, Nat.reduceMul,
      Nat.reducePow, Nat.div_one] at * <;> omega

theorem scalarAt_bound (s : Arm64.State) : scalarAt s < 2 ^ 256 :=
  (readLimbs s.mem (scalar s).base).value_lt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem scalar_at_limb {base : Word} {s : Arm64.State} (inv : Invocation base)
    (active : Active inv s) (sc : s.readReg64 .x20 = (scalar inv.cpu).base) (i : Fin 256) :
    s.mem.read64 (scalarAddress s i) = scalarLimb (scalarAt inv.cpu) (i.val / 64) := by
  have same : s.mem.read64 (scalarAddress s i) =
      inv.cpu.mem.read64 ((scalar inv.cpu).base + BitVec.ofNat 64 (8 * (i.val / 64))) := by
    rw [scalarAddress, sc]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply active.readonly
    intro hit
    apply inv.stackScalar _ ⟨hit, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.scalarValid _ (by
      have := scalar_limb_fits i
      have := j.isLt
      change 8 * (i.val / 64) + j.val < 32
      omega)
  rw [same]
  let index : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  change _ = scalarLimb (readLimbs inv.cpu.mem (scalar inv.cpu).base).value index.val
  rw [limb_value]
  change inv.cpu.mem.read64 ((scalar inv.cpu).base + BitVec.ofNat 64 (8 * index.val)) = _
  have indices : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 := by
    have := index.isLt
    omega
  rcases indices with hi | hi | hi | hi <;>
    simp [hi, readLimbs]

end Discv5.Imported.Secp256k1PointMul.ARM64
