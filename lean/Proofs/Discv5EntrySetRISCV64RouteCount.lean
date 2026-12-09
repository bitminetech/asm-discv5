import Proofs.Discv5EntrySetRISCV64DecisionCount
import Proofs.Discv5EntrySetRISCV64Invoke
import Proofs.Discv5EntrySetRISCV64Geometry
import Proofs.Discv5EntrySetRISCV64Readback
import Proofs.Discv5EntrySetRISCV64Return
import Proofs.Discv5EntrySetRISCV64Full
import Proofs.Discv5EntrySetRISCV64Native

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.CandidateFind.RISCV64 (lowProduct)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem counted_shift_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i false s) (space : count p initial < capacity)
    (inside : i < count p initial) :
    ∃ trace u, Replay base (link initial) s trace u ∧ trace.length ≤ 11000 ∧ ShiftEnd p initial base i u ∧
      Shifted p initial s u i (count p initial) := by
  obtain ⟨decision,t,route,lenDecision,cursor,keeps,memory⟩ := counted_space_decision entry exit space
  have different : i ≠ count p initial := by omega
  have at47 : Cursor p initial base 47 t := by simpa [different] using cursor
  have countReg : t.regs.get? .x23 = some (BitVec.ofNat 64 (count p initial)) := by
    rw [keeps .x23 (by decide) (by decide) (by decide),exit.length]
    simp [count,BitVec.ofNat_toNat]
  obtain ⟨move,at48⟩ := at47.moveAt (j := (48 : SiteIndex)) entry .x24 .x23
    (BitVec.ofNat 64 (count p initial))
    (by simpa [prepared,Gpr.read,read_put_other] using countReg) rfl rfl
  have spills : SpillIntact p initial t := by
    intro a _
    rw [memory]
  have head : ShiftRegisters p initial base i (count p initial)
      (writeAdvance base 47 t .x24 (BitVec.ofNat 64 (count p initial)) (sitePC base 48)) := by
    refine ⟨at48,spills.same rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put,
      keeps,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index,exit.length]
  obtain ⟨loop,u,path,done,shifted,length⟩ := shift_loop_count entry checked head (by omega) (by simpa [capacity] using space)
  have cap : count p initial ≤ 16 := by simpa [capacity] using Nat.le_of_lt space
  refine ⟨_,u,(route.append move).append path,?_,done,⟨?_,?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro k fit byte byteFit
    rw [shifted.slots k fit byte byteFit]
    apply shiftedByte_mem
    change t.mem[_]? = s.mem[_]?
    rw [memory,exit.memory]
  · intro a away readable
    exact (shifted.outside a away readable).trans (by change t.mem[_]? = s.mem[_]?; rw [memory,exit.memory])

theorem counted_append_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base i false s)
    (space : count p initial < capacity) (last : i = count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 3 ∧ ShiftEnd p initial base i t ∧ t.mem = s.mem := by
  obtain ⟨trace,t,run,len,cursor,keeps,memory⟩ := counted_space_decision entry exit space
  have at58 : Cursor p initial base 58 t := by simpa [last] using cursor
  have intact : SpillIntact p initial t := by intro a _; rw [memory]
  refine ⟨trace,t,run,len,⟨at58,intact,?_,?_,?_,?_,?_,?_,?_⟩,memory.trans exit.memory.symm⟩
  all_goals simp [keeps,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index,exit.length]


end Discv5.EntrySet.RISCV64
