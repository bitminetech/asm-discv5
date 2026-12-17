import ImportedProofs.Discv5RequestDispatch.RISCV64Known

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

open Discv5.Bucket.RISCV64 (savedGpr advanceData)

/-- Straight-line edits use only t0, t1 and the program counters. -/
structure Carry (s t : Machine) : Prop where
  known : Known s → Known t
  reg : ∀ r : Register, r ≠ .nextPC → r ≠ .PC → r ≠ .x5 → r ≠ .x6 →
    t.regs.get? r = s.regs.get? r

theorem Carry.refl (s : Machine) : Carry s s := ⟨id,fun _ _ _ _ _ => rfl⟩

theorem Carry.store {u : Machine} (h : Carry s t) (pc : Address)
    (eq : u.regs = (put (put t .nextPC pc) .PC pc).regs) : Carry s u := by
  constructor
  · intro live
    exact (((h.known live).putReg .nextPC pc).putReg .PC pc).same eq
  · intro r n p a b
    rw [eq,read_put_other _ _ _ _ p,read_put_other _ _ _ _ n]
    exact h.reg r n p a b

theorem Carry.advance (h : Carry s t) (pc : Address) (r : Register) (v : RegisterType r)
    (tmp : r = .x5 ∨ r = .x6) : Carry s (advanceData t pc r v) := by
  refine ⟨fun live => (h.known live).advance _ _ _,?_⟩
  intro q n p a b
  have ne : q ≠ r := by rcases tmp with rfl|rfl <;> assumption
  rw [advanceData,read_put_other _ _ _ _ p,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ n]
  exact h.reg q n p a b

theorem Carry.fixed (h : Carry s t) : fixedRegs t = fixedRegs s :=
  Prod.ext (h.reg .x3 (by decide) (by decide) (by decide) (by decide))
    (h.reg .x4 (by decide) (by decide) (by decide) (by decide))

end Discv5.RequestDispatch.RISCV64
