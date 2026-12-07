import Models.Discv5ByteEqualARM64

namespace Discv5.Model.ByteEqual.ARM64

open Arm64

/-- The fetched PC and the effective address of a byte read, when there is one. -/
abbrev Observation := BitVec 64 × Option (BitVec 64)

/-- The loaded instruction determines its observation from the pre-instruction state. -/
def observe (instruction : Instr) (state : State) : Observation :=
  (state.pc, match instruction with
    | .ldr .W32 .B8 false _ address => some (evalAddrMode state address).1
    | _ => none)

/-- The execution relation records observations only for fetched instructions in the leaf. -/
inductive Replay (base : BitVec 64) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {rest : List Observation} (site : Fin 11)
      (here : s.pc = base + BitVec.ofNat 64 (4 * site.val))
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (tail : Replay base ((program base).evalInst instructions[site.val]! s) rest final) :
      Replay base s (observe instructions[site.val]! s :: rest) final

/-- Flags and the six argument/temporary registers may change. All other modeled
state apart from the instruction pointer is preserved. -/
def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, pstate := default }

structure Preserves (initial final : State) : Prop where
  ambientEq : ambient final = ambient initial
  registers : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 →
    i ≠ 4#5 → i ≠ 5#5 → final.regs.read i = initial.regs.read i

end Discv5.Model.ByteEqual.ARM64
