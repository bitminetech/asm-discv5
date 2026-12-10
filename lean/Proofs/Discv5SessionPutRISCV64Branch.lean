import Proofs.Discv5SessionPutRISCV64Jal

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement put_replace)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (executeScalar)

def condition (kind : bop) (x y : Address) : Bool :=
  match kind with
  | .BEQ => x == y
  | .BNE => x != y
  | .BLT => zopz0zI_s x y
  | .BGE => zopz0zKzJ_s x y
  | .BLTU => zopz0zI_u x y
  | .BGEU => zopz0zKzJ_u x y

theorem unsigned_ge (x y : Address) : condition .BGEU x y = decide (y.toNat ≤ x.toNat) := by
  simp [condition, zopz0zKzJ_u, Sail.BitVec.toNatInt]

theorem site_aligned {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have even := (geometry (site_mem i)).1
  have fit := (geometry (site_mem i)).2.1
  change (siteAt i).offset + 2 ≤ 204 at fit
  have bounded := entry.callerValid
  change base.toNat + 208 ≤ 2^64 at bounded
  have aligned := entry.aligned
  unfold sitePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (siteAt i).offset < 2^64 by omega)]
  omega

theorem run_branch {s : Machine} {pc dst x y : Address}
    (kind : bop) (imm : BitVec 13) (lhs rhs : regidx)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s)
    (atPC : s.regs.get? .PC = some pc)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access dst 0 = 0#1)
    (edge : condition kind x y = true → pc + imm.signExtend 64 = dst) :
    (executeScalar (.BTYPE (imm, rhs, lhs, kind))).run s =
      .ok (.Retire_Success ()) (if condition kind x y then put s .nextPC dst else s) := by
  have yes (taken : condition kind x y = true) :
      (jump_to (pc + imm.signExtend 64)).run s = .ok (.Retire_Success ()) (put s .nextPC dst) := by
    rw [edge taken]
    exact permit_jump s dst aligned compressed
  cases kind <;>
    simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar,
      Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE, run_bind, left, right, run_pure]
  all_goals
    simp only [condition] at yes ⊢
    split
    next taken => simpa [run_bind, run_read s .PC pc atPC] using yes taken
    next => rfl

theorem patch_branch {p : Placement} {initial s : Machine} {base phys pc dst x y : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8)
    (kind : bop) (imm : BitVec 13) (lhs rhs : regidx)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s)
    (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access dst 0 = 0#1)
    (edge : condition kind x y = true → pc + imm.signExtend 64 = dst) :
    (executeScalar (.BTYPE (imm, rhs, lhs, kind))).run (patchRAM s phys value) =
      .ok (.Retire_Success ()) (patchRAM (if condition kind x y then put s .nextPC dst else s) phys value) := by
  have patchEntry := patch_entry entry peer value
  have compressed := (patchEntry.platform.profile _ (frame.patch_peer entry peer value).1.1).1
  have runs := run_branch kind imm lhs rhs (patch_execution (commuting_read_x _) left _ _)
    (patch_execution (commuting_read_x _) right _ _) atPC compressed aligned edge
  by_cases taken : condition kind x y = true <;> simpa only [taken, if_true, if_false] using runs

def jumpTo (s : Machine) (next : Address) : Machine := put (put s .nextPC next) .PC next

theorem Cursor.branchAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (kind : bop) (imm : BitVec 13) (lhs rhs : regidx) (x y : Address)
    (left : (rX_bits lhs).run (prepared base i s) = .ok x (prepared base i s))
    (right : (rX_bits rhs).run (prepared base i s) = .ok y (prepared base i s))
    (op : (siteAt i).scalar = .BTYPE (imm, rhs, lhs, kind))
    (edge : if condition kind x y then sitePC base i + imm.signExtend 64 = sitePC base j else
      fall base i = sitePC base j) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have native := run_branch kind imm lhs rhs left right pc
    (entry.platform.profile u c.preparedFrame.1.1).1 (site_aligned entry j)
    (fun yes => by simpa only [yes, if_true] using edge)
  have step : (executeScalar (siteAt i).scalar).run u =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j)) := by
    rw [op]
    cases taken : condition kind x y with
    | false =>
      have future : fall base i = sitePC base j := by simpa only [taken, Bool.false_eq_true, if_false] using edge
      rw [taken] at native
      rw [← future]
      exact native
    | true =>
      simpa only [taken, if_true, u, prepared, put_replace] using native
  apply c.advancePatch entry step _ (read_put _ _ _) (c.frame.put .nextPC _ rfl)
  intro phys value peer
  rw [op]
  have patched := patch_branch entry c.preparedFrame peer value kind imm lhs rhs left right pc
    (site_aligned entry j) (fun yes => by simpa only [yes, if_true] using edge)
  cases taken : condition kind x y with
  | false =>
    have future : fall base i = sitePC base j := by simpa only [taken, Bool.false_eq_true, if_false] using edge
    rw [taken] at patched
    rw [← future]
    exact patched
  | true =>
    simpa only [taken, if_true, u, prepared, put_replace] using patched

end Discv5.SessionPut.RISCV64
