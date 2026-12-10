import Proofs.Discv5SessionPutRISCV64CodeRegions
import Proofs.Discv5SessionPutRISCV64Prepare
import Proofs.Discv5SessionPutRISCV64Control
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (executeScalar)
open Discv5.Bucket.RISCV64 (Placement jump_link)

theorem patch_jal {p : Placement} {initial s : Machine} {base phys pc resume : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc)
    (next : s.regs.get? .nextPC = some resume)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1) :
    (executeScalar (.JAL (imm, .Regidx 1))).run (patchRAM s phys value) =
      .ok (.Retire_Success ()) (patchRAM (put (put s .nextPC (pc + imm.signExtend 64)) .x1 resume) phys value) := by
  have patchEntry := patch_entry entry peer value
  exact jump_link imm pc resume atPC next aligned
    (patchEntry.platform.profile _ (frame.patch_peer entry peer value).1.1).1

def linkedCall (base : Address) (site : Index) (s : Machine) (target resume : Address) : Machine :=
  put (put (put (prepared base site s) .nextPC target) .x1 resume) .PC target

theorem Cursor.callAt {p : Placement} {initial s : Machine} {base target resume : Address} {i : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (branch : sitePC base i + imm.signExtend 64 = target)
    (returns : fall base i = resume)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (linkedCall base i s target resume) ∧
      ObserveFrame p initial (linkedCall base i s target resume) := by
  let u := prepared base i s
  have atPC : u.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans c.pc
  have atNext : u.regs.get? .nextPC = some resume := (read_put _ _ _).trans (congrArg some returns)
  have native := jump_link (s := u) imm _ _ atPC atNext (branch.symm ▸ aligned)
    (entry.platform.profile u c.preparedFrame.1.1).1
  rw [branch] at native
  have effect : (executeScalar (siteAt i).scalar).run u =
      .ok (.Retire_Success ()) (put (put u .nextPC target) .x1 resume) := by
    rw [op]
    exact native
  have next : (put (put u .nextPC target) .x1 resume).regs.get? .nextPC = some target :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pair := PatchSegment.one (retire_at entry c.frame (site_mem i) c.pc effect next)
    (fun phys value peer => by
      apply patch_parent_retirement entry c.frame peer value (site_mem i) c.pc _ next
      rw [op]
      have patched := patch_jal entry c.preparedFrame peer value imm atPC atNext (branch.symm ▸ aligned)
      simpa only [branch] using patched)
  exact ⟨pair,
    ((c.preparedFrame.put .nextPC target rfl).put .x1 resume rfl).put .PC target rfl⟩

theorem find_call {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    PatchSegment p s base (preparedArguments p s base)
      [observed (preparedArguments p s base) (sitePC base 17) (siteAt 17)]
      (linkedCall base 17 (preparedArguments p s base) (findTarget base) (findResume base)) ∧
    ObserveFrame p s (linkedCall base 17 (preparedArguments p s base) (findTarget base) (findResume base)) := by
  have aligned : Sail.BitVec.access (findTarget base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have := find_target_aligned entry
    omega
  have edge : sitePC base 17 + (-178#21).signExtend 64 = findTarget base := find_call_target base
  have returns : fall base 17 = findResume base := by
    change base + 34#64 + 4#64 = base + 38#64
    rw [BitVec.add_assoc]
    rfl
  exact ready.cursor.callAt entry (-178) rfl edge returns aligned

end Discv5.SessionPut.RISCV64
