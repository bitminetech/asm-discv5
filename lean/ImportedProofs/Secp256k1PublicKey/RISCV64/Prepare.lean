import ImportedProofs.Secp256k1PublicKey.RISCV64.PrepareCode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (scalar execute copyPrefix copy_prefix transfer transfer_effect)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256 (byteLength)

def captureWords (s : CPU) (i : Nat) : Addr := (#[s.reg 14, s.reg 15, s.reg 16, s.reg 17])[i]!

def capturedMemory (s : CPU) := writeWords s.mem (s.reg 2) (captureWords s) 4

set_option linter.unusedSimpArgs false in
private theorem capture_effect (s : CPU) :
    execute capture s = { s with pc := s.pc + 8#64, mem := capturedMemory s } := by
  simp (config := {decide := true}) [capture, capturedMemory, captureWords, writeWords, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    CPU.write, CPU.advance, CPU.reg, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem pointer_effect (s : CPU) (lo : Addr) :
    execute (tablePointer lo) s = { s.put 6 (s.pc + 0x3000#64 + lo) with pc := s.pc + 8#64 } := by
  simp (config := {decide := true}) [tablePointer, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

private theorem execute_append (a b : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := List.foldl_append

private theorem copy_pc (s : CPU) (fromOff toOff n : Nat) :
    (execute (copyPrefix 6 2 fromOff toOff 4 2 n) s).pc = s.pc + BitVec.ofNat 64 (6 * n) := by
  induction n with
  | zero => simp [copyPrefix, execute]
  | succ n ih =>
    rw [copyPrefix, execute_append, (transfer_effect _ _ _ _ _ _ _ (by decide)).1, ih]
    simp [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

def xyStart (s : CPU) := execute (tablePointer (-0x3be#64)) (execute capture s)
def zStart (s : CPU) := execute (tablePointer (-0x4c6#64)) (execute copyXY (xyStart s))

structure SourcesAway (s : CPU) : Prop where
  xy : ∀ i < 8, ∀ j : Fin 8, 64 ≤
    (((xyStart s).reg 6 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) -
      ((xyStart s).reg 2 + 32#64)).toNat
  z : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (((zStart s).reg 6 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val) -
      ((zStart s).reg 2 + 96#64)).toNat

structure Prepared (s t : CPU) : Prop where
  pc : t.pc = s.pc + 96#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  xy : (zStart s).mem = writeWords (capturedMemory s) (s.reg 2 + 32#64)
    (fun i => (capturedMemory s).read64 (s.pc + 0x2c4a#64 + BitVec.ofNat 64 (8 * i))) 8
  z : t.mem = writeWords (zStart s).mem (s.reg 2 + 96#64)
    (fun i => (zStart s).mem.read64 (s.pc + 0x2b7a#64 + BitVec.ofNat 64 (40 + 8 * i))) 4

private theorem projected_reg {s t : CPU} {v pc : Addr}
    (h : t = { s.put 6 v with pc := pc }) (r : Reg) :
    t.reg r = (s.put 6 v).reg r := by
  rw [h]
  rfl

private theorem capture_control (s : CPU) :
    (execute capture s).pc = s.pc + 8#64 ∧ (execute capture s).reg 2 = s.reg 2 := by
  rw [capture_effect]
  exact ⟨rfl,rfl⟩

private theorem pointer_control (s : CPU) (lo : Addr) :
    (execute (tablePointer lo) s).pc = s.pc + 8#64 ∧
      (execute (tablePointer lo) s).reg 2 = s.reg 2 := by
  rw [pointer_effect]
  exact ⟨rfl, by simp [CPU.put, CPU.reg]⟩

private theorem copy_stack (s : CPU) (fromOff toOff n : Nat) :
    (execute (copyPrefix 6 2 fromOff toOff 4 2 n) s).reg 2 = s.reg 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyPrefix, execute_append]
    exact ((transfer_effect _ _ _ _ _ _ _ (by decide)).2.2 2 (by decide)).trans ih

theorem prepare_control (s : CPU) :
    (execute prepareOps s).pc = s.pc + 96#64 ∧ (execute prepareOps s).reg 2 = s.reg 2 := by
  simp only [prepareOps, execute_append, copyXY, copyZ]
  constructor
  · simp only [copy_pc, (pointer_control _ _).1, (capture_control _).1, BitVec.add_assoc]
    rfl
  · simp only [copy_stack, (pointer_control _ _).2, (capture_control _).2]

theorem xy_controls (s : CPU) :
    (xyStart s).pc = s.pc + 16#64 ∧ (xyStart s).reg 2 = s.reg 2 ∧
    (xyStart s).reg 6 = s.pc + 0x2c4a#64 ∧ (xyStart s).mem = capturedMemory s := by
  unfold xyStart
  rw [pointer_effect, capture_effect]
  simp (config := {decide := true}) [CPU.put, CPU.reg, BitVec.add_assoc]

private theorem positioned_preserves (t : CPU) (w target : Addr) (r : Reg) (keep : r ≠ 6) :
    ({ t.put 6 w with pc := target }).reg r = t.reg r := by
  change (t.put 6 w).reg r = _
  rw [Crypto.RISCV64.reg_put]
  split
  · rename_i zero
    subst r
    exact (Crypto.RISCV64.reg_zero t).symm
  · rfl

set_option maxRecDepth 12000 in
theorem z_controls (s : CPU) :
    (zStart s).pc = s.pc + 72#64 ∧ (zStart s).reg 2 = s.reg 2 ∧
    (zStart s).reg 6 = s.pc + 0x2b7a#64 ∧
    (zStart s).mem = (execute copyXY (xyStart s)).mem := by
  unfold zStart
  rw [pointer_effect]
  have pc := copy_pc (xyStart s) 0 32 8
  have sp := copy_stack (xyStart s) 0 32 8
  change (execute copyXY (xyStart s)).pc = _ at pc
  change (execute copyXY (xyStart s)).reg 2 = _ at sp
  refine ⟨?_, ?_, ?_, rfl⟩
  · change (execute copyXY (xyStart s)).pc + 8#64 = _
    rw [pc, (xy_controls s).1]
    simp [BitVec.add_assoc]
  · exact (positioned_preserves _ _ _ 2 (by decide)).trans (sp.trans (xy_controls s).2.1)
  · simp (config := {decide := true}) [CPU.put, CPU.reg, pc, (xy_controls s).1, BitVec.add_assoc]

private theorem xy_output (s : CPU) : (xyStart s).reg 18 = s.reg 18 := by
  unfold xyStart
  rw [pointer_effect, capture_effect]
  simp [CPU.put, CPU.reg]

private theorem z_output (s : CPU) (previous : (execute copyXY (xyStart s)).reg 18 = s.reg 18) :
    (zStart s).reg 18 = s.reg 18 := by
  unfold zStart
  rw [pointer_effect]
  exact (positioned_preserves _ _ _ 18 (by decide)).trans previous

attribute [local irreducible] xyStart zStart

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem prepare_values (s : CPU) (apart : SourcesAway s) : Prepared s (execute prepareOps s) := by
  have endState : execute prepareOps s = execute copyZ (zStart s) := by
    simp only [prepareOps, execute_append, zStart, xyStart]
  have x := xy_controls s
  have z := z_controls s
  have xy := copy_prefix (xyStart s) 6 2 0 32 4 2 8 (by decide) (by decide)
    (fun i hi j => by simpa only [Nat.zero_add] using apart.xy i hi j)
  have zz := copy_prefix (zStart s) 6 2 40 96 4 2 4 (by decide) (by decide) apart.z
  have xyKept : (execute copyXY (xyStart s)).reg 18 = (xyStart s).reg 18 := xy.regs 18 (by decide)
  have outputZ := z_output s (xyKept.trans (xy_output s))
  refine ⟨(prepare_control s).1, (prepare_control s).2, ?_, ?_, ?_⟩
  · rw [endState]
    have kept : (execute copyZ (zStart s)).reg 18 = (zStart s).reg 18 := zz.regs 18 (by decide)
    exact kept.trans outputZ
  · rw [z.2.2.2]
    have memory := xy.memory
    rw [x.2.1, x.2.2.1, x.2.2.2] at memory
    simpa only [Nat.zero_add] using memory
  · rw [endState]
    have memory := zz.memory
    rw [z.2.1, z.2.2.1] at memory
    exact memory

end Discv5.Imported.Secp256k1PublicKey.RISCV64
