import Models.Discv5ShellEndpointLinuxRISCV64Flow
import Proofs.RISCV64LinkedFetch

namespace Discv5.ShellEndpoint.LinuxRISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Encoding)

def jumpOffset (l : Local) (width : Address) : Address :=
  match l with
  | .branch _ _ _ off => off.signExtend 64
  | .jump off => off.signExtend 64
  | _ => width

def slotOffset (i : Slot) : Address := BitVec.ofNat 64 (siteAt i).offset
def straightOffset (i : Slot) : Address := BitVec.ofNat 64 (siteAt i).encoding.width

def certified (c : Control) (l : Local) (loc width : Address) : Prop :=
  match c with
  | .advance following => (match l with
    | .branch .. | .returnToLink => False
    | _ => True) ∧ slotOffset following = loc + jumpOffset l width
  | .branch yes no =>
    (match l with | .branch .. => True | _ => False) ∧
      slotOffset yes = loc + jumpOffset l width ∧ slotOffset no = loc + width
  | .returnToLink => l = .returnToLink

private instance (c : Control) (l : Local) (loc width : Address) : Decidable (certified c l loc width) := by
  unfold certified
  cases c <;> cases l <;> infer_instance

theorem control_certified (i : Slot) : certified (control i) (localAt i) (slotOffset i) (straightOffset i) := by
  exact (by decide +kernel : ∀ j : Slot, certified (control j) (localAt j) (slotOffset j) (straightOffset j)) i

private theorem base_add {base loc disp off : Address} (equal : off = loc + disp) :
    base + loc + disp = base + off :=
  (BitVec.add_assoc _ _ _).trans (congrArg (base + ·) equal.symm)

private theorem target_matches_aux (c : Control) (l : Local) (loc width base : Address) (rf : Registers)
    (safe : certified c l loc width) :
    l.target rf (base + loc) (base + loc + width) =
      match choose c l rf with
      | none => rf .ra
      | some following => base + slotOffset following := by
  cases c with
  | advance following =>
    cases l with
    | add | mask | half | shift | bitOr | upper | dword | word | storeDword | storeWord | jump => exact base_add safe.2
    | branch | returnToLink => exact False.elim safe.1
  | branch yes no =>
    cases l with
    | add | mask | half | shift | bitOr | upper | dword | word | storeDword | storeWord | jump | returnToLink => exact False.elim safe.1
    | branch lhs rhs sense off =>
      let test := ((rf lhs == rf rhs) == sense) = true
      change (if test then base + loc + off.signExtend 64 else base + loc + width) =
        base + slotOffset (if test then yes else no)
      by_cases taken : test
      · rw [if_pos taken, if_pos taken]
        exact base_add safe.2.1
      · rw [if_neg taken, if_neg taken]
        exact base_add safe.2.2
  | returnToLink =>
    change l = .returnToLink at safe
    subst l
    rfl

theorem target_matches (base : Address) (i : Slot) (rf : Registers) :
    (localAt i).target rf (sitePC base i)
        (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) =
      match successor i rf with
      | none => rf .ra
      | some following => sitePC base following :=
  target_matches_aux (control i) (localAt i) (slotOffset i) (straightOffset i) base rf (control_certified i)

theorem none_is_return (i : Slot) (rf : Registers) (h : successor i rf = none) :
    localAt i = .returnToLink := by
  have c := control_certified i
  unfold successor at h
  generalize form : localAt i = op at c h ⊢
  generalize layout : control i = edge at c h
  cases edge <;> cases op <;> simp_all [choose, certified]

private instance (i : Slot) : Decidable (ValidSite imageBytes 140 (siteAt i)) := by
  unfold ValidSite
  cases (siteAt i).encoding <;> infer_instance

theorem site_geometry (i : Slot) : ValidSite imageBytes 140 (siteAt i) := by
  exact (by decide +kernel : ∀ j : Slot, ValidSite imageBytes 140 (siteAt j)) i

theorem site_offset (i : Slot) : (siteAt i).offset < 140 :=
  Nat.lt_of_lt_of_le (show (siteAt i).offset < (siteAt i).offset + 2 by omega) (site_geometry i).2.1

theorem site_halfword {base : Address} (align : base.toNat % 4 = 0) (i : Slot) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (base + BitVec.ofNat 64 (siteAt i).offset).toNat % 2 = 0
  have small : (siteAt i).offset < 2^64 := by have k := site_offset i; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  have even := (site_geometry i).2.2.1
  omega

end Discv5.ShellEndpoint.LinuxRISCV64
