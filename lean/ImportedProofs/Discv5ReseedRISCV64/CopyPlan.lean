import ImportedProofs.Discv5ReseedRISCV64.Copy
import Mathlib.Tactic.IntervalCases

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def Populated (m : RegisterMachine) : Prop :=
  ∀ (r : Reg), (readGpr m r).isSome = true

theorem present_of_view {m : RegisterMachine} {s : CPU} (view : RegistersAgree m s) :
    Populated m := by intro r; simp [view.gprs r]

theorem lookup_present_put (m : RegisterMachine) (q r : Register) (value : RegisterType r)
    (h : (m.regs.get? q).isSome = true) :
    ((put m r value).regs.get? q).isSome = true := by
  by_cases eq : q = r
  · subst q
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact h

theorem put_populated (m : RegisterMachine) (r : Register) (value : RegisterType r)
    (h : Populated m) : Populated (put m r value) := by
  intro i
  by_cases zero : i = 0
  · subst i
    rfl
  · unfold readGpr
    rw [if_neg zero]
    have origin := h i
    unfold readGpr at origin
    rw [if_neg zero] at origin
    simp only [Option.isSome_map] at origin ⊢
    exact lookup_present_put m _ r value origin

theorem copy_iteration_populated (p : CopyLayout) (base dst src : Addr) (i : Nat)
    (m : RegisterMachine) (h : Populated m) :
    Populated (Discv5.Copy.RISCV64.iterationPlan p m base dst src i).2 := by
  let byte := Discv5.Copy.RISCV64.virtualMemory p m src
  let q1 := put (put m .nextPC (base + 2#64)) .PC (base + 2#64)
  let q2 := put (put (put q1 .nextPC (base + 6#64)) .x5 (byte.zeroExtend 64)) .PC (base + 6#64)
  let q3 := put (patchRAM (put q2 .nextPC (base + 10#64)) (p.physical dst) byte) .PC (base + 10#64)
  let q4 := put (put (put q3 .nextPC (base + 12#64)) .x10 (dst + 1#64)) .PC (base + 12#64)
  let q5 := put (put (put q4 .nextPC (base + 14#64)) .x11 (src + 1#64)) .PC (base + 14#64)
  let q6 := put (put (put q5 .nextPC (base + 16#64)) .x12 (BitVec.ofNat 64 i)) .PC (base + 16#64)
  have live1 : Populated q1 := put_populated _ _ _ (put_populated _ _ _ h)
  have live2 : Populated q2 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live1))
  have live3 : Populated q3 := put_populated _ _ _ (put_populated _ _ _ live2)
  have live4 : Populated q4 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live3))
  have live5 : Populated q5 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live4))
  have live6 : Populated q6 := put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live5))
  exact put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live6))

theorem copy_loop_populated (p : CopyLayout) (base link : Addr) (n : Nat)
    (m : RegisterMachine) (dst src : Addr) (h : Populated m) :
    Populated (Discv5.Copy.RISCV64.loopPlan p base link n m dst src).2 := by
  induction n generalizing m dst src with
  | zero =>
    change Populated (put (put (put (put (put
      (put m .nextPC (base + 2#64)) .nextPC (base + 18#64)) .PC (base + 18#64))
      .nextPC (base + 20#64)) .nextPC link) .PC link)
    exact put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _
      (put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ h)))))
  | succ n ih =>
    change Populated (Discv5.Copy.RISCV64.loopPlan p base link n
      (Discv5.Copy.RISCV64.iterationPlan p m base dst src n).2 (dst + 1#64) (src + 1#64)).2
    exact ih _ _ _ (copy_iteration_populated p base dst src n m h)

theorem copy_system_stable {m t : RegisterMachine} (kept : Discv5.Copy.RISCV64.Kept m t) :
    SystemRegistersAgree m t := by
  intro r outside
  apply kept.protectedRegisters
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64
open Crypto.ARM64.Imported (address_reconstruct)

private theorem contains_offset {region : Region} (valid : region.Valid) {i : Nat}
    (inside : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  have fits : region.base.toNat + region.size ≤ 2 ^ 64 := valid
  have sum : region.base.toNat + i < 2 ^ 64 := by omega
  have index : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, by omega⟩

theorem actual_copy_plan {p : CopyLayout} {base : Addr} {m out : RegisterMachine}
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

def projectedCPU (out : RegisterMachine) (memory : Memory) : CPU :=
  ⟨(out.regs.get? .PC).getD 0, Vector.ofFn (fun i => (readGpr out (BitVec.ofNat 5 i.val)).getD 0), memory⟩

theorem projected_reg (out : RegisterMachine) (memory : Memory) (r : Reg) :
    (projectedCPU out memory).reg r = (readGpr out r).getD 0 := by
  unfold CPU.reg projectedCPU
  by_cases zero : r = 0
  · subst r
    rw [readGpr_zero]
    rfl
  · rw [if_neg zero, Vector.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem projected_registers {p : CopyLayout} {base : Addr} {m out : RegisterMachine}
    {s : CPU} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events) (view : RegistersAgree m s)
    (memory : Memory) : RegistersAgree out (projectedCPU out memory) := by
  constructor
  · change out.regs.get? .PC = some ((out.regs.get? .PC).getD 0)
    rw [call.returns]
    rfl
  · intro r
    rw [projected_reg]
    have live : Populated out := by
      rw [actual_copy_plan entry call]
      exact copy_loop_populated p base (link m) (output m).size m (pointer m) (sourcePointer m)
        (present_of_view view)
    have somePresent := live r
    cases h : readGpr out r with
    | none => simp [h] at somePresent
    | some value => rfl

theorem projected_stack {m out : RegisterMachine} (kept : Kept m out) (memory memory' : Memory) :
    (projectedCPU out memory).reg 2 = (projectedCPU m memory').reg 2 := by
  rw [projected_reg, projected_reg]
  have eq := kept.protectedRegisters .x2 rfl
  unfold readGpr
  simp only [if_neg (show (2 : Reg) ≠ 0 from by decide)]
  have register : (out.regs.get? .x2).map (fun x => x) =
      (m.regs.get? .x2).map (fun x => x) := congrArg (Option.map (fun x => x)) eq
  exact congrArg (fun x : Option Addr => x.getD 0) register

theorem projected_key_pointer {m out : RegisterMachine} (kept : Kept m out) (memory memory' : Memory) :
    (projectedCPU out memory).reg 9 = (projectedCPU m memory').reg 9 := by
  rw [projected_reg, projected_reg]
  have eq := kept.protectedRegisters .x9 rfl
  unfold readGpr
  simp only [if_neg (show (9 : Reg) ≠ 0 from by decide)]
  have register : (out.regs.get? .x9).map (fun x => x) =
      (m.regs.get? .x9).map (fun x => x) := congrArg (Option.map (fun x => x)) eq
  exact congrArg (fun x : Option Addr => x.getD 0) register


end Discv5.Reseed.RISCV64
