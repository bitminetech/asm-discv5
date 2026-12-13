import ImportedProofs.Secp256k1PointMul.ARM64.Replay

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.P256.ModPow.ARM64 (address)

def doubleArguments : List Arm64.Instr := [address .x0 .sp 0, address .x1 .sp 0]
def addArguments : List Arm64.Instr := [address .x0 .sp 96, address .x1 .sp 0, address .x2 .sp 192]

def doubleJump : Arm64.Instr := .bl (BitVec.ofNat 64 (doubleOffset - doubleCall))
def addJump : Arm64.Instr := .bl (BitVec.ofNat 64 (addOffset - addCall))

def selectOffset : Nat := 0xd8
def selectionLatch : Arm64.Instr := .bCond .CC (-32#64)

def roundLatchCode : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x21 .x21 1 false, .bCond .GE (-96#64)]

theorem double_preparation : checkStraightLine program 0xa0 doubleArguments = true :=
  by decide +kernel

theorem add_preparation : checkStraightLine program 0xac addArguments = true :=
  by decide +kernel

theorem double_call_decodes : decodeAt program doubleCall = some doubleJump :=
  by decide +kernel

theorem add_call_decodes : decodeAt program addCall = some addJump :=
  by decide +kernel

theorem selection_latch_decodes :
    decodeAt program (selectOffset + 32) = some selectionLatch := by decide +kernel

theorem round_latch_decodes : checkStraightLine program 0xfc roundLatchCode = true :=
  by decide +kernel

theorem double_jump_effect {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 doubleCall) :
    let out := execute doubleJump s
    out.pc = doubleBase base ∧ out.readReg64 .lr = base + 0xac#64 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  rw [show execute doubleJump s = (s.writeReg64 .lr (s.pc + 4)).setPC
      (s.pc + BitVec.ofNat 64 (doubleOffset - doubleCall)) by rfl]
  simp only [Arm64.State.setPC, Arm64.State.writeReg64]
  simp [pc, doubleBase, doubleCall, doubleOffset, BitVec.add_assoc,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

theorem add_jump_effect {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 addCall) :
    let out := execute addJump s
    out.pc = addBase base ∧ out.readReg64 .lr = base + 0xbc#64 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  rw [show execute addJump s = (s.writeReg64 .lr (s.pc + 4)).setPC
      (s.pc + BitVec.ofNat 64 (addOffset - addCall)) by rfl]
  simp only [Arm64.State.setPC, Arm64.State.writeReg64]
  simp [pc, addBase, addCall, addOffset, BitVec.add_assoc,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem round_condition :
    ∀ index : Fin 256, Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 index.val) (~~~1#64) true).2 =
      decide (0 < index.val) := by decide +kernel

theorem round_latch_effect (s : Arm64.State) (index : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index.val) :
    let out := runDecoded roundLatchCode s
    out.pc = (if 0 < index.val then s.pc - 92#64 else s.pc + 8#64) ∧
      out.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  let step := execute (.addSubImm .W64 .SUBS .x21 .x21 1 false) s
  have update : step =
      ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
        (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    unfold step execute
    change ((s.writeReg64 .x21 (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE step.pstate = decide (0 < index.val) := by
    rw [update]
    change Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2 = _
    rw [counter]
    exact round_condition index
  dsimp only
  have seq : runDecoded roundLatchCode s = execute (.bCond .GE (-96#64)) step := rfl
  rw [seq]
  have next : execute (.bCond .GE (-96#64)) step =
      if 0 < index.val then step.setPC (step.pc - 96#64) else step.advancePC := by
    change (if Arm64.ConditionHolds .GE step.pstate then step.setPC (step.pc + (-96#64)) else step.advancePC) = _
    rw [condition, BitVec.sub_eq_add_neg]
    by_cases h : 0 < index.val <;> simp [h]
  rw [next]
  have pc : step.pc = s.pc + 4 := by rw [update, pc_advance]; rfl
  have x21 : step.readReg64 .x21 = s.readReg64 .x21 - 1#64 := by rw [update]; rfl
  have mem : step.mem = s.mem := by rw [update]; rfl
  have live : step.status = s.status := by rw [update]; rfl
  by_cases h : 0 < index.val
  · rw [if_pos h, if_pos h]
    refine ⟨?_, x21, mem, live⟩
    change step.pc - 96#64 = s.pc - 92#64
    rw [pc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [if_neg h, if_neg h]
    refine ⟨?_, x21, mem, live⟩
    rw [pc_advance, pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1PointMul.ARM64
