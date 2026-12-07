import Proofs.Discv5LookupDistancesARM64

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline

/-- The arithmetic block can consult only the values listed for its current instruction.
The initial block reads x0 alone; the terminal block exposes both result registers. -/
def liveRegisters : Nat → List (BitVec 5)
  | 8 => [0]
  | 9 => [0, 19]
  | 10 => [19, 20]
  | 11 => [19, 20, 21]
  | 15 | 16 | 17 | 19 | 24 | 25 | 27 => [19, 20, 21, 22, 9]
  | 18 | 26 => [19, 20, 21, 22, 9, 10]
  | 31 => [20, 21]
  | 32 => [0, 21]
  | 33 => [0, 1]
  | _ => [19, 20, 21, 22]

def readsFlags (i : Nat) : Prop := i = 13 ∨ i = 16 ∨ i = 22 ∨ i = 24

def ScalarMatch (base : Address) (real relative : State) : Prop :=
  real.pc = base + relative.pc ∧
    (liveRegisters (relative.pc.toNat / 4)).map real.regs.read =
      (liveRegisters (relative.pc.toNat / 4)).map relative.regs.read ∧
    (readsFlags (relative.pc.toNat / 4) → real.pstate = relative.pstate)

def scalarStart (distance : Nat) : State :=
  ({ pc := 32 } : State).writeReg64 .x0 (BitVec.ofNat 64 distance)

/-- Run only the caller's register-only block using the architectural instruction
semantics. The replay proof supplies the live fetch and full-state framing. -/
def scalarRun : Nat → State → Option (State × List (Fin 40))
  | 0, _ => none
  | fuel + 1, s =>
    if s.pc = 132 then some (s, []) else
    let index := s.pc.toNat / 4
    if h : 8 ≤ index ∧ index < 33 ∧ s.pc = BitVec.ofNat 64 (4 * index) then
      let i : Fin 40 := ⟨index, by omega⟩
      let next := (program 0).evalInst instructions[i.val]! s
      (scalarRun fuel next).map fun (t, trace) => (t, i :: trace)
    else none

def scalarResult (distance : Nat) : Option (Address × Address) :=
  (scalarRun 42 (scalarStart distance)).map fun (s, _) => (s.readReg64 .x0, s.readReg64 .x1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem scalar_result_finite (distance : Fin 257) :
    scalarResult distance.val =
      some (pack (distances distance.val), BitVec.ofNat 64 (distances distance.val).length) := by
  have checked : ∀ d : Fin 257,
      scalarResult d.val = some (pack (distances d.val), BitVec.ofNat 64 (distances d.val).length) := by
    decide +kernel
  exact checked distance

end Discv5.LookupDistances.ARM64
