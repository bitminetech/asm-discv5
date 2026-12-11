import Proofs.Discv5ShellSendARM64WindowsReplay

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline

def abiRegisters (s t : State) : Prop :=
  t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
  t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
  t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
  t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
  t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
  t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
  t.readReg64 .lr = s.readReg64 .lr

def ambientState (s : State) : State :=
  {s with
    pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty,
    sp := 0, vregs := VRegFile.empty, fpsr := 0}

structure Ambient (s t : State) : Prop where
  state : ambientState t = ambientState s
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  simd : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 →
    (t.vregs.read i).truncate 64 = (s.vregs.read i).truncate 64

theorem Ambient.transfer {s t u : State} (prior : Ambient s t) (next : Ambient t u) : Ambient s u :=
  ⟨next.state.trans prior.state, next.x18.trans prior.x18, next.x25.trans prior.x25,
    next.x26.trans prior.x26, next.x27.trans prior.x27, next.x28.trans prior.x28,
    fun i low high => (next.simd i low high).trans (prior.simd i low high)⟩

theorem Volatile.ambient (abi : Volatile) (u : State) (value : BitVec 32) :
    Ambient u (abi.return value u) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i low high
  change (if 8 ≤ i.toNat ∧ i.toNat < 16 then
    (abi.simd i).extractLsb' 64 64 ++ (u.vregs.read i).truncate 64 else abi.simd i).truncate 64 = _
  rw [if_pos ⟨low, high⟩]
  exact BitVec.setWidth_append_eq_right

end Discv5.ShellSend.ARM64.Windows
