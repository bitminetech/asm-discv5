import Proofs.Discv5ENRTextDecodeRISCV64Platform

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stack stackPointer slotAddress snapshot destination destination_type restoreValue savedGpr)

private theorem destination_changed (i : Nat) : changedRegister (destination i) = true := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

theorem restored_frame {p : Placement} {s start : Machine} {base output : Address}
    (frame : RamFrame p s start output) (n : Nat) :
    RamFrame p s (restored s start base n) output := by
  induction n with
  | zero => exact frame
  | succ n ih =>
    let next := restorePC base (n+1)
    have staged := ih.writeRegister .nextPC next rfl
    have save : RamFrame p s (restoreValue (put (restored s start base n) .nextPC next) n (snapshot s n)) output :=
      staged.writeRegister (destination n) (cast (destination_type n).symm (snapshot s n)) (destination_changed n)
    exact save.writeRegister .PC next rfl

theorem return_from_platform {p : Placement} {s t : Machine} {base input output link : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (mapping : StackMapping p s) (intact : StackIntact p s t base)
    (pc : t.regs.get? .PC = some (base+326#64))
    (sp : t.regs.get? .x2 = some (stack s).base)
    (linkReg : s.regs.get? .x1 = some link) (linkAligned : Sail.BitVec.access link 0 = 0#1)
    (knownSaved : ∀ i < 13, (savedGpr s i).isSome) :
    ReturnGrant p s t base link := by
  have load : ∀ i < 13, ReadBoundary p
      (put (restored s t base i) .nextPC (restorePC base (i+1))) (slotAddress s i) 8 := by
    intro i fit
    have ready := (restored_frame (base:=base) frame i).writeRegister .nextPC (restorePC base (i+1)) rfl
    exact platform.read _ ready _ 8 (.inr rfl) (stack_slot_aligned platform.extents i fit)
      (.inr (.inr (scratch_slot_span platform.extents i fit)))
  have epilogue : EpilogueGrant p s t base := ⟨pc,sp,intact,mapping,
    stack_slot_aligned platform.extents,fun i _ => platform.execution (restored_frame frame i),
    load,platform.execution (restored_frame frame 13)⟩
  have out : RamFrame p s (released s t base) output :=
    (restored_frame frame 13).writeLinear .x2 (stackPointer s) (base+354#64) rfl
  have ready := out.writeRegister .nextPC (base+356#64) rfl
  have mode := platform.profile _ ready
  exact ⟨epilogue,linkReg,linkAligned,knownSaved,platform.execution out,mode.1,mode.2.2.2⟩

theorem returned_frame {p : Placement} {s t : Machine} {base output link : Address}
    (frame : RamFrame p s t output) : RamFrame p s (returned s t base link) output := by
  have out : RamFrame p s (released s t base) output :=
    (restored_frame frame 13).writeLinear .x2 (stackPointer s) (base+354#64) rfl
  exact (((out.writeRegister .nextPC (base+356#64) rfl).writeRegister .nextPC link rfl).writeRegister .PC link rfl)

end Discv5.ENRTextDecode.RISCV64
