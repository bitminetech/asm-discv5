import Proofs.Discv5OnAddNodeRISCV64Prepare
import Models.Discv5CopyRISCV64Replay

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement advanceData pushState allocation patchWord word_regs)
open Discv5.NodeAdd.RISCV64 (branchState)

def Present (s : Machine) (r : Register) := ∃ x, s.regs.get? r = some x
def Extends (s t : Machine) := ∀ r, Present s r → Present t r

namespace Extends
variable {s t u : Machine}

theorem refl (s : Machine) : Extends s s := fun _ h => h

theorem trans (h : Extends s t) (k : Extends t u) : Extends s u :=
  fun r found => k r (h r found)

theorem putReg (h : Extends s t) (r : Register) (v : RegisterType r) : Extends s (put t r v) := by
  intro q found
  by_cases eq : q = r
  · subst q
    exact ⟨_,read_put _ _ _⟩
  · obtain ⟨x,atQ⟩ := h q found
    exact ⟨x,(read_put_other _ _ _ _ eq).trans atQ⟩

theorem patch (h : Extends s t) (a x : Address) : Extends s (patchWord t a x) := by
  intro q found
  unfold Present
  rw [word_regs]
  exact h q found

theorem advance (h : Extends s t) (pc : Address) (r : Register) (v : RegisterType r) :
    Extends s (advanceData t pc r v) :=
  ((h.putReg .nextPC pc).putReg r v).putReg .PC pc

theorem push (p : Placement) (s : Machine) (base : Address) (n : Nat) :
    Extends s (pushState p s base n) := by
  induction n with
  | zero =>
    unfold pushState allocation
    exact (((refl s).putReg .nextPC _).putReg .x2 _).putReg .PC _
  | succ n ih =>
    rw [pushState]
    exact ((ih.putReg .nextPC _).patch _ _).putReg .PC _

theorem check (l : Layout) (p : Placement) (s : Machine) (base : Address) :
    Extends s (checked l p s base) := by
  unfold checked guarded guardCompare guardMoves branchState
  exact ((((((push p s base 13).advance _ .x26 _).advance _ .x9 _).advance _ .x18 _).advance _ .x17 _).putReg .nextPC _).putReg .PC _

theorem after_copy (h : ∀ r, Copy.RISCV64.WritableRegister r = false → Present s r → Present t r)
    (k : Extends t u) (pc : Present u .PC) (npc : Present u .nextPC) (tmp : Present u .x5)
    (a : Present u .x10) (b : Present u .x11) (c : Present u .x12) : Extends s u := by
  intro r found
  by_cases x : r = .PC
  · subst r; exact pc
  by_cases y : r = .nextPC
  · subst r; exact npc
  by_cases z : r = .x5
  · subst r; exact tmp
  by_cases i : r = .x10
  · subst r; exact a
  by_cases j : r = .x11
  · subst r; exact b
  by_cases k' : r = .x12
  · subst r; exact c
  apply k r
  apply h r _ found
  unfold Copy.RISCV64.WritableRegister
  split <;> first | rfl | contradiction

end Extends
end Discv5.OnAddNode.RISCV64
