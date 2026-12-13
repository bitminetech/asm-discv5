import ImportedProofs.Secp256k1PublicKey.RISCV64.ExitAuthority
import ImportedProofs.Secp256k1PublicKey.RISCV64.SuccessResources

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (execute transfer transfer_effect copyPrefix)

set_option linter.unusedSimpArgs false in
private theorem transfer_trace (s : CPU) (rd wr : Nat) :
    dataTrace ((transfer 6 2 rd wr 4 2).map Op.core) s =
      [[.read (s.reg 6 + BitVec.ofNat 64 rd) .double], [.write (s.reg 2 + BitVec.ofNat 64 wr) .double]] := by
  simp (config := {decide := true}) [transfer, dataTrace, Op.step, Op.accesses, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.write,
    CPU.reg, Vector.getElem_set, BitVec.add_zero]

def copyGroups (src dst : Addr) (rd wr : Nat) : Nat → List (List Access)
  | 0 => []
  | n+1 => copyGroups src dst rd wr n ++
      [[.read (src + BitVec.ofNat 64 (rd + 8*n)) .double], [.write (dst + BitVec.ofNat 64 (wr + 8*n)) .double]]

theorem copy_trace (s : CPU) (rd wr n : Nat) :
    dataTrace ((copyPrefix 6 2 rd wr 4 2 n).map Op.core) s = copyGroups (s.reg 6) (s.reg 2) rd wr n ∧
    (execute (copyPrefix 6 2 rd wr 4 2 n) s).reg 6 = s.reg 6 ∧
    (execute (copyPrefix 6 2 rd wr 4 2 n) s).reg 2 = s.reg 2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [copyPrefix, List.map_append, dataTrace_append, core_execution, transfer_trace, ih.1, ih.2.1, ih.2.2]
    constructor
    · rfl
    · rw [show ∀ a b s, execute (a ++ b) s = execute b (execute a s) from fun _ _ _ => List.foldl_append]
      exact ⟨((transfer_effect _ _ _ _ _ _ _ (by decide)).2.2 6 (by decide)).trans ih.2.1,
        ((transfer_effect _ _ _ _ _ _ _ (by decide)).2.2 2 (by decide)).trans ih.2.2⟩

set_option linter.unusedSimpArgs false in
private theorem capture_trace (s : CPU) : dataTrace (capture.map Op.core) s =
    [[.write (s.reg 2) .double], [.write (s.reg 2 + 8#64) .double],
      [.write (s.reg 2 + 16#64) .double], [.write (s.reg 2 + 24#64) .double]] := by
  simp (config := {decide := true}) [capture, dataTrace, Op.step, Op.accesses, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.write,
    CPU.reg, Vector.getElem_set, BitVec.add_zero]

private theorem pointer_trace (s : CPU) (lo : Addr) :
    dataTrace ((tablePointer lo).map Op.core) s = [[], []] := rfl

def prepareGroups (pc sp : Addr) : List (List Access) :=
  [[.write sp .double], [.write (sp+8#64) .double],
    [.write (sp+16#64) .double], [.write (sp+24#64) .double]] ++ [[], []] ++
  copyGroups (pc + 0x2c4a#64) sp 0 32 8 ++ [[], []] ++
  copyGroups (pc + 0x2b7a#64) sp 40 96 4

set_option maxRecDepth 20000 in
theorem prepare_trace (s : CPU) :
    dataTrace (prepareOps.map Op.core) s = prepareGroups s.pc (s.reg 2) := by
  simp only [prepareOps, List.map_append, dataTrace_append, core_execution, capture_trace, pointer_trace]
  change _ ++ dataTrace (copyXY.map Op.core) (xyStart s) ++ _ ++
    dataTrace (copyZ.map Op.core) (zStart s) = _
  simp only [copyXY, copyZ]
  rw [(copy_trace (xyStart s) 0 32 8).1, (copy_trace (zStart s) 40 96 4).1,
    (xy_controls s).2.1, (xy_controls s).2.2.1, (z_controls s).2.1, (z_controls s).2.2.1]
  rfl

set_option maxRecDepth 20000 in
theorem prepare_certified {base : Addr} {s : CPU} (text : TextAdmission base s)
    (pc : s.pc = base + 0x1ae#64)
    (data : ∀ grp ∈ prepareGroups s.pc (s.reg 2), ∀ a ∈ grp, a.permitted s.mem = true) :
    WrapperCertified base s (prepareOps.map Op.core) := by
  apply linear_fragment_certified (off := 0x1ae) text pc
  · decide +kernel
  · decide +kernel
  · apply data_admitted_of_trace
    rw [prepare_trace]
    exact data

def callMultiplyOps := mulArguments.map Op.core ++ [mulJump]

set_option maxRecDepth 12000 in
theorem multiply_call_certified {base : Addr} {s : CPU} (text : TextAdmission base s)
    (pc : s.pc = base + 0x20e#64) : WrapperCertified base s callMultiplyOps := by
  apply linear_fragment_certified (off := 0x20e) text pc
  · decide +kernel
  · decide +kernel
  · change DataAdmitted s callMultiplyOps
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩

set_option maxRecDepth 12000 in
theorem affine_call_certified {base : Addr} {s : CPU} (text : TextAdmission base s)
    (pc : s.pc = base + 0x218#64) : WrapperCertified base s throughAffine := by
  apply linear_fragment_certified (off := 0x218) text pc
  · decide +kernel
  · decide +kernel
  · change DataAdmitted s throughAffine
    exact ⟨rfl, rfl, rfl, trivial⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem multiply_prefix_certified {base : Addr} {s : CPU}
    (text : TextAdmission base s) (front : WrapperCertified base s dispatchOps)
    (pc : (dispatched s).pc = base + 0x1ae#64)
    (data : ∀ grp ∈ prepareGroups (dispatched s).pc ((dispatched s).reg 2),
      ∀ a ∈ grp, a.permitted (dispatched s).mem = true) :
    WrapperCertified base s throughMultiply := by
  have afterFront := text.after front
  rw [execute_dispatch] at afterFront
  have setup := prepare_certified afterFront pc data
  have afterSetup := afterFront.after setup
  rw [core_execution] at afterSetup
  have site : (execute prepareOps (dispatched s)).pc = base + 0x20e#64 := by
    rw [(prepare_control _).1, pc, BitVec.add_assoc]
    rfl
  have call := multiply_call_certified afterSetup site
  unfold throughMultiply
  simp only [List.append_assoc]
  apply front.append
  rw [execute_dispatch]
  apply setup.append
  rw [core_execution]
  exact call

end Discv5.Imported.Secp256k1PublicKey.RISCV64
