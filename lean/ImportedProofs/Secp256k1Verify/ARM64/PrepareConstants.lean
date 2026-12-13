import ImportedProofs.Secp256k1Verify.ARM64.PrepareHash
import ImportedProofs.Secp256k1Verify.ARM64.PrepareTransfers
import ImportedProofs.Secp256k1Verify.ARM64.MemoryGrants
import ImportedProofs.Secp256k1Verify.Point

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure CurveConstants (s : State) : Prop where
  gx : (readLimbs s.mem (s.pc + 0x1318#64)).value =
    0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097
  gy : (readLimbs s.mem (s.pc + 0x1338#64)).value =
    0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2
  b3 : (readLimbs s.mem (s.pc + 0x1358#64)).value = 0x1500005025
  exp : (readLimbs s.mem (s.pc + 0x1398#64)).value = Secp256k1PointAffine.inverseExponent

theorem Entry.fieldOriginal {s : State} (h : Entry s) :
    (readLimbs s.mem (s.pc + 0x1248#64)).value = Secp256k1LiftX.prime := by
  have value := h.modulus
  change (readLimbs s.mem ((s.pc + 0x320#64) + 0xf28#64)).value = _ at value
  rw [BitVec.add_assoc] at value
  exact value

theorem Entry.fieldOneOriginal {s : State} (h : Entry s) :
    (readLimbs s.mem (s.pc + 0x1270#64)).value = 0x1000003d1 := by
  have value := h.one
  change (readLimbs s.mem ((s.pc + 0x320#64) + 0xf50#64)).value = _ at value
  rw [BitVec.add_assoc] at value
  exact value

theorem Entry.linkedLimbs {s t : State} (h : Entry s) (frame : BodyFrame s t)
    (off : Nat) (fits : off + 32 ≤ 0x1418) :
    readLimbs t.mem (s.pc + BitVec.ofNat 64 off) = readLimbs s.mem (s.pc + BitVec.ofNat 64 off) :=
  read_limbs_on h.imageGrant.valid (h.linkedCells frame) off fits

structure PrepareReturn (s t u : State) (target : Nat) : Prop where
  stack : u.sp = t.sp
  output : u.readReg64 .x22 = t.readReg64 .x22
  modulus : u.readReg64 .x26 = t.readReg64 .x26
  live : u.status = .Running
  memory : ∃ w : Words, u.mem = writeLimbs t.mem (t.sp + BitVec.ofNat 64 target) w
  frame : BodyFrame s u

theorem Entry.oneSetup {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + 0x13c#64) (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (frame : BodyFrame s t) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 4 ∧ out.pc = s.pc + 0x14c#64 ∧
      PrepareReturn s t out 768 ∧ (readLimbs out.mem (out.sp + 768#64)).value = 1 ∧ tail = decodedEvents storeOne t ∧ out = runDecoded storeOne t := by
  let out := runDecoded storeOne t
  have writable := h.localWrite run sp 768 (by decide)
  have effect : SetOne t out := set_one t writable
  have tail := fragment one_checked pc (run.keeps_code (h.code .verify)) (effect.live.trans live)
  refine ⟨_, out, run.append tail, by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]; rfl, ?_, ⟨effect.stack, effect.output, effect.orderPtr, effect.live.trans live,
    ⟨_, effect.memory⟩, frame.afterLocalStore h sp 768 (by decide) _ effect.memory⟩, ?_, rfl, rfl⟩
  · rw [effect.pc, pc, BitVec.add_assoc]
    rfl
  · rw [effect.stack]
    exact set_one_value t writable

private theorem stack_pointer (s : State) :
    runDecoded [address .x16 .sp 0] s = (s.writeReg64 .x16 s.sp).advancePC := by
  simp [address, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, addWithCarry64_add]

theorem Entry.r2Setup {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + 0x14c#64) (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (modulus : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset)
    (frame : BodyFrame s t) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 7 ∧ out.pc = s.pc + 0x168#64 ∧
      PrepareReturn s t out 800 ∧ (readLimbs out.mem (out.sp + 800#64)).value = montgomeryR2 ∧ tail = decodedEvents copyOrderR2 t ∧ out = runDecoded copyOrderR2 t := by
  let u := runDecoded [address .x16 .sp 0] t
  have setup : u = (t.writeReg64 .x16 t.sp).advancePC := stack_pointer t
  have memory : u.mem = t.mem := by rw [setup]; rfl
  have table : u.readReg64 .x26 = t.readReg64 .x26 := by rw [setup]; rfl
  have output : u.readReg64 .x22 = t.readReg64 .x22 := by rw [setup]; rfl
  have destination : u.readReg64 .x16 = t.sp := by rw [setup]; rfl
  have stack : u.sp = t.sp := by rw [setup]; rfl
  have running : u.status = .Running := by rw [setup]; exact live
  have atCopy : u.pc = t.pc + 4#64 := by rw [setup]; rfl
  have writable : Crypto.P256.ModAdd.ARM64.WriteBlock u.mem (u.readReg64 .x16 + 800#64) := by
    rw [destination, memory]
    exact h.localWrite run sp _ (by decide)
  have recordAddr : u.readReg64 .x26 + 72#64 = s.pc + BitVec.ofNat 64 (orderRecordOffset + 72) := by
    rw [table, modulus, BitVec.add_assoc, BitVec.ofNat_add]
  have readable : Crypto.P256.ModAdd.ARM64.ReadBlock u.mem (u.readReg64 .x26 + 72#64) := by
    rw [recordAddr, memory]
    exact h.linkedBlock run _ (by decide)
  let out := runDecoded copyOrderR2 t
  have phase : out = runDecoded (copyLimbs .x16 .x26 800 72) u := by
    change runDecoded ([address .x16 .sp 0] ++ copyLimbs .x16 .x26 800 72) t = _
    rw [run_append]
  have copy := copy_limbs u .x16 .x26 800 72 (.inr rfl) (.inr rfl) (by decide) (by decide) readable writable
  have outLive : out.status = .Running := by rw [phase, copy.live]; exact running
  have step := fragment r2_checked pc (run.keeps_code (h.code .verify)) outLive
  have wrote : out.mem = writeLimbs t.mem (t.sp + 800#64)
      (readLimbs t.mem (s.pc + BitVec.ofNat 64 (orderRecordOffset + 72))) := by
    rw [phase, copy.memory, memory, destination, recordAddr]
  have outSP : out.sp = t.sp := by rw [phase, copy.stack]; exact stack
  refine ⟨_, out, run.append step, by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]; rfl, ?_, ⟨outSP, ?_, ?_, outLive, ⟨_, wrote⟩,
    frame.afterLocalStore h sp 800 (by decide) _ wrote⟩, ?_, rfl, rfl⟩
  · rw [phase, copy.pc, atCopy, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [phase, copy.output, output]
  · rw [phase, copy.orderPtr, table]
  · rw [outSP, wrote, Crypto.P256.ModPow.ARM64.limbs_written, h.linkedLimbs frame _ (by decide)]
    exact h.orderR2


theorem Entry.tablePointer {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (off : Nat) (delta : Word)
    (checked : checkStraightLine image off [.adr false .x17 delta] = true)
    (pc : t.pc = s.pc + BitVec.ofNat 64 off) (live : t.status = .Running) :
    LinkedExecution (images s.pc) s (events ++ decodedEvents [.adr false .x17 delta] t)
      ((t.writeReg64 .x17 (t.pc + delta)).advancePC) := by
  exact run.append (fragment checked pc (run.keeps_code (h.code .verify)) live)

theorem Entry.copyTable {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (off dst src arg : Nat)
    (checked : checkStraightLine image off (copyLimbs .sp .x17 dst arg) = true)
    (pc : t.pc = s.pc + BitVec.ofNat 64 off) (sp : t.sp = s.sp - 928#64)
    (live : t.status = .Running) (frame : BodyFrame s t)
    (addr : t.readReg64 .x17 + BitVec.ofNat 64 arg = s.pc + BitVec.ofNat 64 src)
    (dstFits : dst + 32 ≤ 832) (srcFits : src + 32 ≤ 0x1418) (argFits : arg < 4096) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 6 ∧
      out.pc = s.pc + BitVec.ofNat 64 (off + 24) ∧
      PrepareReturn s t out dst ∧ out.readReg64 .x17 = t.readReg64 .x17 ∧
      out.mem = writeLimbs t.mem (t.sp + BitVec.ofNat 64 dst)
        (readLimbs s.mem (s.pc + BitVec.ofNat 64 src)) ∧
      tail = decodedEvents (copyLimbs .sp .x17 dst arg) t ∧ out = runDecoded (copyLimbs .sp .x17 dst arg) t := by
  let out := runDecoded (copyLimbs .sp .x17 dst arg) t
  have reads : Crypto.P256.ModAdd.ARM64.ReadBlock t.mem
      (t.readReg64 .x17 + BitVec.ofNat 64 arg) := by
    rw [addr]
    exact h.linkedBlock run _ srcFits
  have writes : Crypto.P256.ModAdd.ARM64.WriteBlock t.mem
      (t.readReg64 .sp + BitVec.ofNat 64 dst) := h.localWrite run sp dst dstFits
  have effect := copy_limbs t .sp .x17 dst arg (.inl rfl) (.inl rfl) (by omega) argFits reads writes
  have outLive := effect.live.trans live
  have step := fragment checked pc (run.keeps_code (h.code .verify)) outLive
  have wrote : out.mem = writeLimbs t.mem (t.sp + BitVec.ofNat 64 dst)
      (readLimbs s.mem (s.pc + BitVec.ofNat 64 src)) := by
    rw [effect.memory, addr, h.linkedLimbs frame _ srcFits]
    rfl
  refine ⟨_, out, run.append step, by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]; rfl, ?_, ⟨effect.stack, effect.output, effect.orderPtr,
    outLive, ⟨_, wrote⟩, frame.afterLocalStore h sp dst dstFits _ wrote⟩, effect.source, wrote, rfl, rfl⟩
  rw [effect.pc, pc, BitVec.add_assoc, BitVec.ofNat_add]

theorem generator_pointer_checked :
    checkStraightLine image 0x168 [.adr false .x17 0x11b0] = true := by decide +kernel
theorem generator_x_checked :
    checkStraightLine image 0x16c (copyLimbs .sp .x17 96 0) = true := by decide +kernel
theorem generator_y_checked :
    checkStraightLine image 0x184 (copyLimbs .sp .x17 128 32) = true := by decide +kernel
theorem field_pointer_checked :
    checkStraightLine image 0x19c [.adr false .x17 0x10ac] = true := by decide +kernel
theorem generator_z_checked :
    checkStraightLine image 0x1a0 (copyLimbs .sp .x17 160 40) = true := by decide +kernel


structure GeneratorReturn (s t u : State) : Prop where
  stack : u.sp = t.sp
  output : u.readReg64 .x22 = t.readReg64 .x22
  modulus : u.readReg64 .x26 = t.readReg64 .x26
  live : u.status = .Running
  frame : BodyFrame s u
  x : (readLimbs u.mem (u.sp + 96#64)).value =
    (readLimbs s.mem (s.pc + 0x1318#64)).value
  y : (readLimbs u.mem (u.sp + 128#64)).value =
    (readLimbs s.mem (s.pc + 0x1338#64)).value
  z : (readLimbs u.mem (u.sp + 160#64)).value =
    (readLimbs s.mem (s.pc + 0x1270#64)).value
  memory : ∀ p, ¬ (localSlot s 96 96).Contains p → u.mem.cells p = t.mem.cells p

theorem Entry.generatorSetup {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (pc : t.pc = s.pc + 0x168#64)
    (sp : t.sp = s.sp - 928#64) (live : t.status = .Running) (frame : BodyFrame s t) :
    ∃ all out, LinkedExecution (images s.pc) s (events ++ all) out ∧ all.length = 20 ∧ out.pc = s.pc + 0x1b8#64 ∧
      GeneratorReturn s t out ∧ all = decodedEvents copyGenerator t ∧ out = runDecoded copyGenerator t := by
  let a := (t.writeReg64 .x17 (t.pc + 0x11b0#64)).advancePC
  have runA : LinkedExecution (images s.pc) s _ a :=
    h.tablePointer run 0x168 0x11b0#64 generator_pointer_checked pc live
  have pcA : a.pc = s.pc + BitVec.ofNat 64 0x16c := by
    change t.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ptrA : a.readReg64 .x17 = s.pc + 0x1318#64 := by
    change t.pc + 0x11b0#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ptrX : a.readReg64 .x17 + BitVec.ofNat 64 0 = s.pc + BitVec.ofNat 64 0x1318 := by
    rw [ptrA, BitVec.add_zero]
  obtain ⟨tailX, x, runX, lenX, pcX, retX, ptrAfterX, wroteX, eventsX, endX⟩ :=
    h.copyTable runA 0x16c 96 0x1318 0 generator_x_checked pcA sp live (frame.transfer (fun _ _ => rfl)) ptrX
      (by decide) (by decide) (by decide)
  have ptrY : x.readReg64 .x17 + BitVec.ofNat 64 32 = s.pc + BitVec.ofNat 64 0x1338 := by
    rw [ptrAfterX, ptrA, BitVec.add_assoc]
    rfl
  have spX : x.sp = s.sp - 928#64 := retX.stack.trans sp
  obtain ⟨tailY, y, runY, lenY, pcY, retY, _, wroteY, eventsY, endY⟩ :=
    h.copyTable runX 0x184 128 0x1338 32 generator_y_checked pcX spX retX.live retX.frame ptrY
      (by decide) (by decide) (by decide)
  let b := (y.writeReg64 .x17 (y.pc + 0x10ac#64)).advancePC
  have runB : LinkedExecution (images s.pc) s _ b :=
    h.tablePointer runY 0x19c 0x10ac#64 field_pointer_checked pcY retY.live
  have pcB : b.pc = s.pc + BitVec.ofNat 64 0x1a0 := by
    change y.pc + 4#64 = _
    rw [pcY, BitVec.add_assoc]
    rfl
  have ptrZ : b.readReg64 .x17 + BitVec.ofNat 64 40 = s.pc + BitVec.ofNat 64 0x1270 := by
    change (y.pc + 0x10ac#64) + 40#64 = _
    rw [pcY, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have spY : y.sp = s.sp - 928#64 := retY.stack.trans spX
  obtain ⟨tailZ, out, runZ, lenZ, pcZ, retZ, _, wroteZ, eventsZ, endZ⟩ :=
    h.copyTable runB 0x1a0 160 0x1270 40 generator_z_checked pcB spY retY.live (retY.frame.transfer (fun _ _ => rfl)) ptrZ
      (by decide) (by decide) (by decide)
  have keepsX := h.localWriteKeeps spX retY.stack 128 96 (by decide) (by decide) (by decide) _ wroteY
  have keepsXZ := h.localWriteKeeps (t := b) spY retZ.stack 160 96 (by decide) (by decide) (by decide) _ wroteZ
  have keepsY := h.localWriteKeeps (t := b) spY retZ.stack 160 128 (by decide) (by decide) (by decide) _ wroteZ
  have join : out.sp = t.sp := retZ.stack.trans (retY.stack.trans retX.stack)
  let all := decodedEvents [.adr false .x17 0x11b0] t ++ tailX ++ tailY ++
    decodedEvents [.adr false .x17 0x10ac] y ++ tailZ
  refine ⟨all, out, ?_, ?_, pcZ, ⟨join, retZ.output.trans (retY.output.trans retX.output),
    retZ.modulus.trans (retY.modulus.trans retX.modulus), retZ.live, retZ.frame, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [all, List.append_assoc] using runZ
  · dsimp only [all]
    simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, lenX, lenY, lenZ]
    rfl
  · change (readLimbs out.mem (out.sp + BitVec.ofNat 64 96)).value = _
    rw [keepsXZ]
    change (readLimbs y.mem (y.sp + BitVec.ofNat 64 96)).value = _
    rw [keepsX, retX.stack, wroteX, Crypto.P256.ModPow.ARM64.limbs_written]
  · change (readLimbs out.mem (out.sp + BitVec.ofNat 64 128)).value = _
    rw [keepsY]
    change (readLimbs y.mem (y.sp + BitVec.ofNat 64 128)).value = _
    rw [retY.stack, wroteY, Crypto.P256.ModPow.ARM64.limbs_written]
  · rw [retZ.stack, wroteZ, Crypto.P256.ModPow.ARM64.limbs_written]
  · intro p outside
    have off (o : Nat) (fit : o + 32 ≤ 96) : ¬ (localSlot s (96 + o) 32).Contains p := by
      intro hit
      exact outside (Crypto.HMACSHA256.regionSlice_subset (stack s) (928 + (96 + o)) 32 (928 + 96) 96
        h.stackGrant.toReadable.valid (by omega) (by omega) (by change 928 + 96 + 96 ≤ 1856; decide) p hit)
    rw [wroteZ, h.writeLocalFrame (t := b) spY 160 (by decide) _ p (off 64 (by decide))]
    change y.mem.cells p = t.mem.cells p
    rw [wroteY, h.writeLocalFrame spX 128 (by decide) _ p (off 32 (by decide)),
      wroteX, h.writeLocalFrame (t := a) sp 96 (by decide) _ p (off 0 (by decide))]
    rfl
  · have adrA : a = runDecoded [.adr false .x17 0x11b0] t := rfl
    have adrB : b = runDecoded [.adr false .x17 0x10ac] y := rfl
    simp only [all, copyGenerator, decodedEvents_append, ← adrA, ← endX, ← endY, ← adrB,
      eventsX, eventsY, eventsZ, List.append_assoc]
  · unfold copyGenerator
    rw [run_append, run_append, run_append, run_append]
    change out = runDecoded (copyLimbs .sp .x17 160 40)
      (runDecoded [.adr false .x17 0x10ac]
        (runDecoded (copyLimbs .sp .x17 128 32) (runDecoded (copyLimbs .sp .x17 96 0) a)))
    rw [← endX, ← endY]
    exact endZ

end Discv5.Imported.Secp256k1Verify.ARM64
