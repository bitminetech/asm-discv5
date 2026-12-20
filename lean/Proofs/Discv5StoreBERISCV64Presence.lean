import Proofs.Discv5CopyRISCV64Presence
import Proofs.Discv5StoreBERISCV64Contract
import Requirements.Discv5StoreBERISCV64

namespace Discv5.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE Discv5.StoreBE.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem iteration_present (p : Placement) (s : RAMMachine) (base ptr value : Address)
    (i : Nat) : RegistersPresent s (iterationPlan p s base ptr value i).2 := by
  let q1 := put (put s .nextPC (base + 8)) .PC (base + 8)
  let q2 := put (put (put q1 .nextPC (base + 10)) .x5 (bitCount i)) .PC (base + 10)
  let q3 := put (put (put q2 .nextPC (base + 14)) .x6
    (value >>> ((bitCount i).toNat % 64))) .PC (base + 14)
  let q4 := put (patchRAM (put q3 .nextPC (base + 18)) (p.physical ptr)
    (byteAt value i)) .PC (base + 18)
  let q5 := put (put (put q4 .nextPC (base + 20)) .x10 (ptr + 1)) .PC (base + 20)
  have one : RegistersPresent s q1 := ((RegistersPresent.refl s).write .nextPC (base + 8)).write .PC (base + 8)
  have two : RegistersPresent s q2 := ((one.write .nextPC (base + 10)).write .x5 (bitCount i)).write .PC (base + 10)
  have three : RegistersPresent s q3 := ((two.write .nextPC (base + 14)).write .x6
    (value >>> ((bitCount i).toNat % 64))).write .PC (base + 14)
  have four : RegistersPresent s q4 := (three.write .nextPC (base + 18)).write .PC (base + 18)
  have five : RegistersPresent s q5 := ((four.write .nextPC (base + 20)).write .x10 (ptr + 1)).write .PC (base + 20)
  exact ((five.write .nextPC (base + 22)).write .nextPC (base + 4)).write .PC (base + 4)

private theorem loop_present (p : Placement) (base value back : Address)
    (n : Nat) (s : RAMMachine) (ptr : Address) :
    RegistersPresent s (loopPlan p base value back n s ptr).2 := by
  induction n generalizing ptr s with
  | zero =>
    have a := (((RegistersPresent.refl s).write .nextPC (base + 8)).write .nextPC
      (base + 22)).write .PC (base + 22)
    exact ((a.write .nextPC (base + 24)).write .nextPC back).write .PC back
  | succ n ih => exact (iteration_present p s base ptr value n).trans (ih _ (ptr + 1))

theorem RegistersPresent.store {p : Placement} {base : Address} {s t : RAMMachine}
    {events : List Access} (entry : Entry p base s) (done : Call base s t events) :
    RegistersPresent s t := by
  obtain ⟨path,_,returned,_⟩ := fetchedCall_tagged entry.ram entry.loaded entry.codeAligned
    entry.imageFit entry.outputFit entry.atEntry entry.outputRegister entry.valueRegister
    entry.lengthRegister entry.linkRegister entry.linkAligned entry.length
  have first : ∀ e ∈ publicTrace base (pointer s) (output s).size, e.pc ≠ link s := by
    intro e member same
    obtain ⟨i,fit,located⟩ := trace_pcs member
    apply entry.returnOutside
    rw [← same,located]
    have bound : base.toNat + 24 ≤ 2 ^ 64 := entry.imageFit
    simp only [Region.Contains,codeRegion,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,by omega⟩
  rw [(retires_first_unique done.retires path.forget done.returns returned done.first first).1]
  have init := (((RegistersPresent.refl s).write .nextPC (base + 4)).write .x5
    (bitCount (count s).toNat)).write .PC (base + 4)
  exact init.trans (loop_present p base (inputValue s) (link s) (count s).toNat _ (pointer s))

end Discv5.RISCV64
