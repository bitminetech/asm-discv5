import Proofs.Discv5ENRTextDecodeRISCV64PadStep

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def PadFixed (r : GPR) : Prop := r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29

instance (r : GPR) : Decidable (PadFixed r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

structure PadPath (base : Address) (s : Machine) (events : List PublicAccess) (t : Machine) : Prop where
  observed : ObservedSteps base s events t
  memory : t.mem = s.mem
  fixed : ∀ r, PadFixed r → r.get t = r.get s

theorem PadPath.trans {base : Address} {s t u : Machine} {a b : List PublicAccess}
    (left : PadPath base s a t) (right : PadPath base t b u) :
    PadPath base s (a ++ b) u :=
  ⟨left.observed.append right.observed, right.memory.trans left.memory,
    fun r h => (right.fixed r h).trans (left.fixed r h)⟩

theorem PadPath.branch {base : Address} {s : Machine} {events : List PublicAccess}
    {fall dest : Address} {take : Bool}
    (step : ObservedSteps base s events (padBranch s fall dest take)) :
    PadPath base s events (padBranch s fall dest take) :=
  ⟨step, padBranch_mem _ _ _ _, fun r _ => padBranch_get _ _ _ _ r⟩

theorem PadPath.write {base : Address} {s : Machine} {events : List PublicAccess}
    {r : GPR} {v pc : Address} (writes : r = .x5 ∨ r = .x7 ∨ r = .x28 ∨ r = .x29)
    (step : ObservedSteps base s events (linear s r v pc)) :
    PadPath base s events (linear s r v pc) := by
  refine ⟨step, linear_memory _ _ _ _, ?_⟩
  intro q h
  apply linear_get_other
  rcases writes with h5 | h7 | h28 | h29
  · exact h5.symm ▸ h.1
  · exact h7.symm ▸ h.2.1
  · exact h28.symm ▸ h.2.2.1
  · exact h29.symm ▸ h.2.2.2

def padHeadTrace (base : Address) : List PublicAccess :=
  pcEvents base [174, 356, 360]

theorem pad_head {p : Placement} {s t : Machine} {base input output length : Address}
    (start : PadAt p s t base output 57) (platform : LinuxPlatform p s base input output)
    (len : GPR.x19.get t = some length) :
    ∃ u, PadPath base t (padHeadTrace base) u ∧
      PadAt p s u base output (if Guard.equal.test (length &&& 2#64) 0 then 141 else 123) := by
  obtain ⟨first, a⟩ := start.jump (j := 121) platform 182 rfl rfl rfl
  obtain ⟨second, b⟩ := a.mask (j := 122) platform .x19 .x5 2 length rfl
    ((padBranch_get _ _ _ true .x19).trans len) rfl rfl
  have maskReg := linear_get_same
    (padBranch t (sitePC base 57 + BitVec.ofNat 64 (siteAt 57).encoding.width) (sitePC base 121) true)
    .x5 (length &&& 2#64) (sitePC base 122) (by decide)
  obtain ⟨third, c⟩ := b.jumpBranch (yes := 141) (no := 123) platform .equal .x5 .x0 72
    (length &&& 2#64) 0 rfl maskReg rfl rfl rfl rfl
  exact ⟨_, (PadPath.branch first |>.trans (PadPath.write (.inl rfl) second)).trans
    (PadPath.branch third), c⟩

theorem pad_load {p : Placement} {s t : Machine} {base input output length text addr : Address}
    (start : PadAt p s t base output 123) (platform : LinuxPlatform p s base input output)
    (len : GPR.x19.get t = some length) (body : GPR.x9.get t = some text)
    (address : text + length = addr + 1#64) (readable : Span (inputRegion p s input) addr 1) :
    let byte := (Discv5.Copy.RISCV64.codeView p t).byteAt addr
    ∃ u, PadPath base t [pcEvent base 364, dataReadEvent base 368 addr 1] u ∧
      PadAt p s u base output 125 ∧ GPR.x7.get u = some (byte.zeroExtend 64) := by
  obtain ⟨first, a⟩ := start.add (j := 124) platform .x9 .x19 .x7 text length rfl body len rfl rfl
  have pointer : GPR.x7.get (linear t .x7 (text + length) (sitePC base 124)) = some (addr + 1#64) := by
    rw [← address]
    exact linear_get_same _ _ _ _ (by decide)
  obtain ⟨second, b⟩ := a.loadLast platform pointer readable
  have same : (Discv5.Copy.RISCV64.codeView p
      (linear t .x7 (text + length) (sitePC base 124))).byteAt addr =
      (Discv5.Copy.RISCV64.codeView p t).byteAt addr := by
    unfold Discv5.Copy.RISCV64.codeView Discv5.Copy.RISCV64.virtualMemory
    change _ = _
    rw [linear_memory]
  exact ⟨_, (PadPath.write (.inr (.inl rfl)) first).trans
    (PadPath.write (.inr (.inl rfl)) second), b,
    (linear_get_same _ _ _ _ (by decide)).trans (congrArg (fun byte : BitVec 8 => some (byte.zeroExtend 64)) same)⟩

end Discv5.ENRTextDecode.RISCV64
