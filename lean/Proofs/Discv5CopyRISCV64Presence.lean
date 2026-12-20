import Requirements.Discv5CopyRISCV64
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.RISCV64

open LeanRV64D
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Copy.RISCV64

/-- A write can change a register's value but cannot remove its slot from Sail's map. -/
def RegistersPresent (s t : RAMMachine) :=
  ∀ r : Register, (s.regs.get? r).isSome = true → (t.regs.get? r).isSome = true

theorem RegistersPresent.refl (s : RAMMachine) : RegistersPresent s s := fun _ h => h

theorem RegistersPresent.trans {s t u : RAMMachine}
    (first : RegistersPresent s t) (second : RegistersPresent t u) : RegistersPresent s u :=
  fun r h => second r (first r h)

theorem lookup_present_put (m : RAMMachine) (q r : Register) (value : RegisterType r)
    (h : (m.regs.get? q).isSome = true) :
    ((put m r value).regs.get? q).isSome = true := by
  by_cases eq : q = r
  · subst q
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact h

theorem RegistersPresent.write {s t : RAMMachine} (keep : RegistersPresent s t)
    (r : Register) (value : RegisterType r) : RegistersPresent s (put t r value) :=
  fun q h => lookup_present_put t q r value (keep q h)

private def Present (q : Register) (m : RAMMachine) := (m.regs.get? q).isSome = true

variable {q : Register}

private theorem put_populated (m : RAMMachine) (r : Register) (value : RegisterType r)
    (h : Present q m) : Present q (put m r value) := lookup_present_put m q r value h

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem copy_iteration_populated (p : Placement) (base dst src : Address) (i : Nat)
    (m : RAMMachine) (h : Present q m) :
    Present q (Discv5.Copy.RISCV64.iterationPlan p m base dst src i).2 := by
  let byte := Discv5.Copy.RISCV64.virtualMemory p m src
  let q1 := put (put m .nextPC (base + 2#64)) .PC (base + 2#64)
  let q2 := put (put (put q1 .nextPC (base + 6#64)) .x5 (byte.zeroExtend 64)) .PC (base + 6#64)
  let q3 := put (patchRAM (put q2 .nextPC (base + 10#64)) (p.physical dst) byte) .PC (base + 10#64)
  let q4 := put (put (put q3 .nextPC (base + 12#64)) .x10 (dst + 1#64)) .PC (base + 12#64)
  let q5 := put (put (put q4 .nextPC (base + 14#64)) .x11 (src + 1#64)) .PC (base + 14#64)
  let q6 := put (put (put q5 .nextPC (base + 16#64)) .x12 (BitVec.ofNat 64 i)) .PC (base + 16#64)
  have live1 : Present q q1 := put_populated _ _ _ (put_populated _ _ _ h)
  have live2 : Present q q2 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live1))
  have live3 : Present q q3 := put_populated _ _ _ (put_populated _ _ _ live2)
  have live4 : Present q q4 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live3))
  have live5 : Present q q5 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live4))
  have live6 : Present q q6 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live5))
  exact put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live6))

private theorem copy_loop_populated (p : Placement) (base link : Address) (n : Nat)
    (m : RAMMachine) (dst src : Address) (h : Present q m) :
    Present q (Discv5.Copy.RISCV64.loopPlan p base link n m dst src).2 := by
  induction n generalizing m dst src with
  | zero =>
    change Present q (put (put (put (put (put
      (put m .nextPC (base + 2#64)) .nextPC (base + 18#64)) .PC (base + 18#64))
      .nextPC (base + 20#64)) .nextPC link) .PC link)
    exact put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _
      (put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ h)))))
  | succ n ih =>
    change Present q (Discv5.Copy.RISCV64.loopPlan p base link n
      (Discv5.Copy.RISCV64.iterationPlan p m base dst src n).2 (dst + 1#64) (src + 1#64)).2
    exact ih _ _ _ (copy_iteration_populated p base dst src n m h)


private theorem contains_offset {region : Region} (valid : region.Valid) {i : Nat}
    (inside : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  have fits : region.base.toNat + region.size ≤ 2 ^ 64 := valid
  have sum : region.base.toNat + i < 2 ^ 64 := by omega
  have index : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, by omega⟩

private theorem copy_return_state {p : Placement} {base : Address} {m out : RAMMachine}
    {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events) :
    out = (loopPlan p base (link m) (output m).size m (pointer m) (sourcePointer m)).2 := by
  have countReg : m.regs.get? .x12 = some (BitVec.ofNat 64 (output m).size) := by
    simpa [output] using entry.lengthRegister
  obtain ⟨path, _, returns, _⟩ := loop_fetched entry.ram (Kept.refl m) (RAMFrame.refl _ _) entry.loaded
    entry.codeAligned entry.imageFit entry.atEntry entry.outputRegister entry.sourceRegister
    entry.linkRegister entry.linkAligned (output m).size (count m).isLt countReg
      (fun _ => contains_offset entry.outputFit) (fun _ => contains_offset entry.inputFit)
  have first : ∀ e ∈ publicTrace base (output m).size (pointer m) (sourcePointer m), e.pc ≠ link m := by
    intro e h same
    obtain ⟨i, inside, location⟩ := trace_pcs h
    apply entry.returnOutside
    rw [← same, location]
    exact contains_offset entry.imageFit inside
  exact (retires_first_unique call.retires path.forget call.returns returns call.first first).1


theorem RegistersPresent.copy {p : Placement} {base : Address} {m out : RAMMachine}
    {events : List Access} (entry : Entry p base m) (call : Call base m out events) :
    RegistersPresent m out := by
  rw [copy_return_state entry call]
  intro r h
  exact copy_loop_populated (q := r) p base (link m) (output m).size m (pointer m) (sourcePointer m) h

end Discv5.RISCV64
