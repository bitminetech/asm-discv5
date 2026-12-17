import ImportedProofs.Discv5RequestDispatch.RISCV64Linear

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

def Known (s : Machine) := ∀ i < 13, ∃ v, savedGpr s i = some v

theorem Known.same (h : Known s) (eq : t.regs = s.regs) : Known t := by
  intro i hi
  obtain ⟨v,hv⟩ := h i hi
  refine ⟨v,?_⟩
  unfold savedGpr at *
  rw [eq]
  exact hv

theorem Known.putReg (h : Known s) (r : Register) (v : RegisterType r) : Known (put s r v) := by
  have step (q : Register) (before : ∃ w, s.regs.get? q = some w) :
      ∃ w, (put s r v).regs.get? q = some w := by
    by_cases eq : q = r
    · subst q; exact ⟨v,read_put _ _ _⟩
    rw [read_put_other _ _ _ _ eq]
    exact before
  intro i hi
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step .x1 (h 0 (by decide))
  · exact step .x8 (h 1 (by decide))
  · exact step .x9 (h 2 (by decide))
  · exact step .x18 (h 3 (by decide))
  · exact step .x19 (h 4 (by decide))
  · exact step .x20 (h 5 (by decide))
  · exact step .x21 (h 6 (by decide))
  · exact step .x22 (h 7 (by decide))
  · exact step .x23 (h 8 (by decide))
  · exact step .x24 (h 9 (by decide))
  · exact step .x25 (h 10 (by decide))
  · exact step .x26 (h 11 (by decide))
  · exact step .x27 (h 12 (by decide))

theorem Known.advance (h : Known s) (pc : Address) (r : Register) (v : RegisterType r) :
    Known (advanceData s pc r v) :=
  ((h.putReg .nextPC pc).putReg r v).putReg .PC pc

end Discv5.RequestDispatch.RISCV64
