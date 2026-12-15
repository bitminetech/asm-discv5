import Proofs.Discv5OnAddNodeRISCV64NodeLoad
import Proofs.Discv5OnAddNodeRISCV64Registers

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr advanceData)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def nodeArgs (l : Layout) (base : Address) (s : Machine) :=
  sendNode l base (tested base 0 s)

theorem args_present (l : Layout) (base : Address) (s : Machine) :
    Extends s (nodeArgs l base s) := by
  unfold nodeArgs sendNode tested branchState called
  have test := ((Extends.refl s).putReg .nextPC (sitePC base (statusTarget 0))).putReg .PC (sitePC base (statusTarget 0))
  exact (((((((test.advance _ .x10 _).advance _ .x17 _).advance _ .x17 _).advance _ .x11 _).advance _ .x12 _).putReg .nextPC _).putReg .x1 _).putReg .PC _

theorem Extends.saved {s t : Machine} (ext : Extends s t)
    (init : ∀ i < 13, ∃ value, savedGpr s i = some value) :
    ∀ i < 13, ∃ value, savedGpr t i = some value := by
  intro i hi
  match i with
  | 0 => exact ext .x1 (init 0 (by decide))
  | 1 => exact ext .x8 (init 1 (by decide))
  | 2 => exact ext .x9 (init 2 (by decide))
  | 3 => exact ext .x18 (init 3 (by decide))
  | 4 => exact ext .x19 (init 4 (by decide))
  | 5 => exact ext .x20 (init 5 (by decide))
  | 6 => exact ext .x21 (init 6 (by decide))
  | 7 => exact ext .x22 (init 7 (by decide))
  | 8 => exact ext .x23 (init 8 (by decide))
  | 9 => exact ext .x24 (init 9 (by decide))
  | 10 => exact ext .x25 (init 10 (by decide))
  | 11 => exact ext .x26 (init 11 (by decide))
  | 12 => exact ext .x27 (init 12 (by decide))
  | _ + 13 => omega

theorem args_registers (l : Layout) (base : Address) (s : Machine)
    (sp : s.regs.get? .x2 = some l.childSP) :
    let t := nodeArgs l base s
    t.regs.get? .PC = some (childPC base .addNode) ∧
    t.regs.get? .x10 = some l.workspace.base ∧ t.regs.get? .x11 = some l.output.base ∧
    t.regs.get? .x12 = some l.record.base ∧ t.regs.get? .x2 = some l.childSP ∧
    t.regs.get? .x1 = some (sitePC base 49) := by
  dsimp only [nodeArgs,sendNode,called,tested,branchState]
  refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
  all_goals
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    try unfold advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    first | exact read_put _ _ _ | exact sp

end Discv5.OnAddNode.RISCV64
