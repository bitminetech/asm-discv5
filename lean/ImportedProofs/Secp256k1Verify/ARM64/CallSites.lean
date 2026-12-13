import ImportedProofs.Secp256k1Verify.ARM64.Replay

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem pointMul_replay {base : Word} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointMul.ARM64.images (base + BitVec.ofNat 64 pointMulOffset)) s events out) :
    LinkedExecution (images base) s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op r events allowed live site fetched rest ih =>
    exact .step (imageAt := images base) (routine := .pointMul r) allowed live site fetched ih

theorem pointAdd_replay {base : Word} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointAdd.ARM64.images (base + BitVec.ofNat 64 pointAddOffset)) s events out) :
    LinkedExecution (images base) s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op r events allowed live site fetched rest ih =>
    exact .step (imageAt := images base) (routine := .pointAdd r) allowed live site fetched ih

inductive Child
  | mul | power | scalar | add | affine
deriving DecidableEq, Repr

def Child.entryOffset : Child → Nat
  | .mul => 0xe20
  | .power => 0xd40
  | .scalar => pointMulOffset
  | .add => pointAddOffset
  | .affine => affineOffset

inductive Site
  | encodeS | inverse | encodeHash | scaleHash | decodeU1 | encodeR | scaleR | decodeU2
  | generatorProduct | keyProduct | sum | normalize
deriving DecidableEq, Repr

def Site.child : Site → Child
  | .inverse => .power
  | .generatorProduct | .keyProduct => .scalar
  | .sum => .add
  | .normalize => .affine
  | _ => .mul

def Site.offset : Site → Nat
  | .encodeS => 0x1c8
  | .inverse => 0x1dc
  | .encodeHash => 0x1f0
  | .scaleHash => 0x204
  | .decodeU1 => 0x218
  | .encodeR => 0x22c
  | .scaleR => 0x240
  | .decodeU2 => 0x254
  | .generatorProduct => 0x264
  | .keyProduct => 0x274
  | .sum => 0x284
  | .normalize => 0x290

def Site.destination : Site → Nat
  | .encodeS | .encodeHash | .encodeR => 736
  | .inverse => 640
  | .scaleHash | .decodeU1 => 672
  | .scaleR | .decodeU2 => 704
  | .generatorProduct => 192
  | .keyProduct => 288
  | .sum => 384
  | .normalize => 480

def Site.operand : Site → Nat
  | .encodeS => 576
  | .inverse | .scaleHash | .scaleR => 736
  | .encodeHash => 608
  | .decodeU1 | .generatorProduct => 672
  | .encodeR => 544
  | .decodeU2 | .keyProduct => 704
  | .sum => 192
  | .normalize => 384

def Site.other : Site → Nat
  | .encodeS | .encodeHash | .encodeR => 800
  | .scaleHash | .scaleR => 640
  | .decodeU1 | .decodeU2 => 768
  | .generatorProduct => 96
  | .keyProduct => 0
  | .sum => 288
  | .inverse | .normalize => 0

def Site.arguments (site : Site) : List Instr :=
  [address .x0 .sp site.destination, address .x1 .sp site.operand] ++
    match site.child with
    | .mul => [address .x2 .sp site.other, mov .x3 .x26]
    | .power => [.adr false .x2 (BitVec.ofNat 64 (inverseExponentOffset - (site.offset - 8))), mov .x3 .x26]
    | .scalar | .add => [address .x2 .sp site.other]
    | .affine => []

def Site.argumentOffset (site : Site) : Nat := site.offset - 4 * site.arguments.length

def Site.branch (site : Site) : Instr := .bl (BitVec.ofNat 64 (site.child.entryOffset - site.offset))

theorem Site.checked (site : Site) :
    checkStraightLine image site.argumentOffset site.arguments = true ∧
    Crypto.Poly1305.ARM64.decodeAt image site.offset = some site.branch := by
  cases site <;> decide +kernel

def Site.enter (site : Site) (s : State) : State :=
  execute site.branch (runDecoded site.arguments s)

structure CallOperands (site : Site) (base : Word) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 site.child.entryOffset
  lr : t.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  stack : t.sp = s.sp
  status : t.status = s.status
  memory : t.mem = s.mem
  destination : t.readReg64 .x0 = s.sp + BitVec.ofNat 64 site.destination
  first : t.readReg64 .x1 = s.sp + BitVec.ofNat 64 site.operand
  second : t.readReg64 .x2 =
    match site.child with
    | .power => base + BitVec.ofNat 64 inverseExponentOffset
    | .affine => s.readReg64 .x2
    | _ => s.sp + BitVec.ofNat 64 site.other
  modulus : t.readReg64 .x3 =
    match site.child with
    | .mul | .power => s.readReg64 .x26
    | _ => s.readReg64 .x3
  outPtr : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem Site.operands (site : Site) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset) :
    CallOperands site base s (site.enter s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [Site.enter, Site.branch, Site.arguments, Site.argumentOffset,
      Site.offset, Site.child, Child.entryOffset, pointMulOffset, pointAddOffset, affineOffset,
      inverseExponentOffset, Site.destination, Site.operand, Site.other, address, mov, execute, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      RegFile.write, RegFile.read, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x22, Reg.x26, Reg.lr,
      addWithCarry64_add, pc, BitVec.add_assoc]

theorem Site.replay (site : Site) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) :
    LinkedExecution (images base) s
      (decodedEvents site.arguments s ++ [instructionObservation site.branch (runDecoded site.arguments s)])
      (site.enter s) := by
  have effects := site.operands base s pc
  let mid := runDecoded site.arguments s
  have midLive : mid.status = .Running := by
    change (site.enter s).status = .Running
    exact effects.status.trans live
  have start := fragment site.checked.1 pc loaded midLive
  have sitePC : mid.pc = base + BitVec.ofNat 64 site.offset := by
    have h := effects.lr
    change mid.pc + 4#64 = base + BitVec.ofNat 64 (site.offset + 4) at h
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    bv_omega
  have tail := one_step
    (op := site.branch) (.call (BitVec.ofNat 64 (site.child.entryOffset - site.offset)))
    site.checked.2 (by cases site <;> decide) sitePC (start.keeps_code loaded) midLive (effects.status.trans live)
  exact start.append tail

end Discv5.Imported.Secp256k1Verify.ARM64
