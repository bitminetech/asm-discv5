import Requirements.Discv5ShellNowX86_64Linux
import Proofs.Discv5ENREndpointX86_64Memory

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset writeN_frame)

theorem loan_valid {g : Grants} {s : Cpu} (e : Entry g s) : (timespec s.regs.rsp).Valid :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 24) _) e.frameValid

theorem loan_in_frame {sp a : Val} (loan : (timespec sp).Contains a) : (frame sp).Contains a :=
  ⟨loan.1, Nat.lt_of_lt_of_le loan.2 (Nat.add_le_add_left (by decide : 16 ≤ 24) _)⟩

theorem loanByte {g : Grants} {s : Cpu} (e : Entry g s) (j : Nat) (fit : j < 16) :
    (timespec s.regs.rsp).Contains ((timespec s.regs.rsp).base + BitVec.ofNat 64 j) :=
  region_offset _ (loan_valid e) j fit

theorem loanHighByte {g : Grants} {s : Cpu} (e : Entry g s) (j : Nat) (fit : j < 8) :
    (timespec s.regs.rsp).Contains ((timespec s.regs.rsp).base + 8 + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact loanByte e _ (by omega)

private theorem copyFrame (p a : Val) (m : Mem) (writes : List (Fin 16 × BitVec 8))
    (outside : ∀ j : Fin 16, a ≠ p + BitVec.ofNat 64 j.val) :
    (writes.foldl (fun data (i, byte) => data.write (p + BitVec.ofNat 64 i.val) byte) m).read a = m.read a := by
  induction writes generalizing m with
  | nil => rfl
  | cons cell cells ih =>
    obtain ⟨i, byte⟩ := cell
    rw [List.foldl_cons, ih, Mem.read_write_ne _ _ _ _ (outside i)]

theorem writeClockFrame {g : Grants} {s : Cpu} (e : Entry g s) (m : Mem) (c : ClockCompletion)
    (a : Val) (outside : ¬(timespec s.regs.rsp).Contains a) :
    (c.writeMemory (timespec s.regs.rsp).base m).read a = m.read a := by
  cases c with
  | sample v saved =>
    unfold ClockCompletion.writeMemory Mem.writeSize
    rw [writeN_frame, writeN_frame]
    · intro i fit equal
      exact outside (equal ▸ loanByte e i (by change i < 8 at fit; omega))
    · intro i fit equal
      exact outside (equal ▸ loanHighByte e i fit)
  | error errno positive bounded writes saved =>
    unfold ClockCompletion.writeMemory
    apply copyFrame
    intro j eq
    exact outside (eq ▸ loanByte e j.val j.isLt)

theorem returnBytes {g : Grants} {s : Cpu} (e : Entry g s) (m : Mem) (c : ClockCompletion) :
    (c.writeMemory (timespec s.regs.rsp).base m).readSize .q s.regs.rsp = m.readSize .q s.regs.rsp := by
  apply Mem.readN_congr
  intro j fit
  apply writeClockFrame e
  intro inside
  exact e.returnSeparate _ (region_offset _ e.returnSlotValid j fit) (loan_in_frame inside)

end Discv5.ShellNow.X86_64.Linux
