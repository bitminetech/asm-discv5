import ImportedProofs.Secp256k1Sign.RecordAdvanceRISCV64
import ImportedProofs.Discv5ReseedRISCV64.CopyPlan

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects Populated
  present_of_view projectedCPU projected_reg)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RLPBytes.RISCV64 (Retains Entry Kept link completed_registers)
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 36000
set_option maxHeartbeats 5100000

variable {s t : RegisterMachine} {init : CPU} {p : Placement} {base : Addr}
  {xs : List UInt8} {events : List RLPBytes.RISCV64.Access} {layout : TranslatedMemory}

theorem retained_gprs (keep : Retains s t) (start : Populated s) : Populated t := by
  intro r
  by_cases zero : r = 0
  · subst r
    rfl
  have old := start r
  simp only [readGpr, if_neg zero, Option.isSome_map] at old ⊢
  exact keep _ old

theorem kept_system (keep : Kept s t) : SystemRegistersAgree s t := by
  intro r outside
  apply keep.protectedRegisters
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem EncodedField.returns (done : EncodedField p base xs s t events)
    (entry : Entry p s base) (view : VirtualState layout s init)
    {m : Memory} (ram : layout.Agrees t m) :
    VirtualState layout t (projectedCPU t m) ∧ (projectedCPU t m).pc = link s ∧
      SystemRegistersAgree s t ∧ NativeEffects s t ∧ RAMFrame p.ordinary s t := by
  have regs := retained_gprs (completed_registers entry done.run) (present_of_view view.regs)
  have kept := done.restored.2.2.2
  have safe := _root_.RISCV64.discv5_rlp_bytes.equal.memorySafety p s base t events entry done.run
  have pc : (projectedCPU t m).pc = link s := by
    change (t.regs.get? .PC).getD 0 = _
    rw [done.restored.1];rfl
  refine ⟨⟨⟨by rw [pc,done.restored.1],?_⟩,ram⟩,pc,kept_system kept,
    ⟨kept.effects,kept.tags,kept.choice,kept.counter⟩,safe.2.2⟩
  intro r
  rw [projected_reg]
  have has := regs r
  cases h : readGpr t r with
  | none => simp [h] at has
  | some v => rfl

theorem retained_reg {r : Reg} {m : Memory} (fromView : RegistersAgree s init)
    (keep : readGpr t r = readGpr s r) : (projectedCPU t m).reg r = init.reg r := by
  rw [projected_reg,keep,fromView.gprs]
  rfl

theorem EncodedField.registers (done : EncodedField p base xs s t events)
    (view : RegistersAgree s init) (m : Memory) :
    let u := projectedCPU t m
    u.reg 2 = init.reg 2 ∧ u.reg 9 = init.reg 9 ∧ u.reg 19 = init.reg 19 ∧
      u.reg 20 = init.reg 20 ∧ u.reg 10 = init.reg 10 + BitVec.ofNat 64 (field xs).length := by
  have kept := done.restored.2.2.2.protectedRegisters
  have cur := view.gprs 10
  rw [show readGpr s 10 = (s.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at cur
  refine ⟨retained_reg view ?_,retained_reg view ?_,retained_reg view ?_,retained_reg view ?_,?_⟩
  · exact congrArg (Option.map id) done.restored.2.1
  · exact congrArg (Option.map id) (kept .x9 rfl)
  · exact congrArg (Option.map id) (kept .x19 rfl)
  · exact congrArg (Option.map id) (kept .x20 rfl)
  · rw [projected_reg,show readGpr t 10 = (t.regs.get? .x10).map id from rfl,done.cursor,
      RLPBytes.RISCV64.pointer,cur]
    rfl

end Discv5.RecordBuild.RISCV64
