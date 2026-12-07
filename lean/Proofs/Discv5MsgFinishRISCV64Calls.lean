import Proofs.Discv5MsgFinishRISCV64Prepare
import Proofs.Discv5RLPHeaderEthLib
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

abbrev CheckedHeader := Equal RLPHeader.RISCV64.requirements
abbrev CheckedCopy := Equal Copy.RISCV64.requirements

def childState (base : Address) (i : Fin 57) (s : Machine) (target resume : Address) : Machine :=
  put (put (put (prepared base i s) .nextPC target) .x1 resume) .PC target

theorem child_frame {p : Placement} {s t : Machine} {base target resume : Address} {i : Fin 57}
    (c : Cursor p s base i t) : Frame p s (childState base i t target resume) :=
  ((((c.frame.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl)

theorem direct_call {p : Placement} {s t : Machine} {base target resume : Address} {i : Fin 57}
    (entry : Entry p s base) (c : Cursor p s base i t) (offset : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (offset, .Regidx 1))
    (targetEq : sitePC base i + offset.signExtend 64 = target)
    (resumeEq : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = resume)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    BodyReplay base (link s) t [event base i] (childState base i t target resume) := by
  let current := prepared base i t
  have frame := c.frame.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) rfl
  have pc : current.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans c.pc
  have next : current.regs.get? .nextPC = some resume :=
    (read_put _ _ _).trans (congrArg some resumeEq)
  have native := jump_link (s := current) offset _ _ pc next (targetEq.symm ▸ aligned)
    (entry.platform.profile current frame.stable.1).1
  rw [targetEq] at native
  have eff : (executeScalar (siteAt i).scalar).run current =
      .ok (.Retire_Success ()) (put (put current .nextPC target) .x1 resume) := by
    rw [opcode]
    exact native
  have run := retire_at entry c.frame (site_mem i) c.pc eff
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have noData : effectiveAddress t (siteAt i) = 0 := by simp [effectiveAddress, opcode]
  simpa only [observed, childState, event, noData] using run

theorem header_align {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (headerTarget base).toNat % 4 = 0 := by
  have lower := entry.calleesBelow
  rw [headerTarget, BitVec.toNat_sub_of_le (by change 7920 ≤ base.toNat; omega)]
  have h := entry.alignment
  change (base.toNat - 7920) % 4 = 0
  omega

theorem copy_align {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (copyTarget base).toNat % 4 = 0 := by
  rw [copyTarget, BitVec.toNat_sub_of_le entry.calleesBelow]
  have h := entry.alignment
  have lower := entry.calleesBelow
  change (base.toNat - 8144) % 4 = 0
  omega

theorem child_stack_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (stack s).base.toNat % 16 = 0 := by
  rw [stack_nat entry]
  have high := entry.stackLower
  have alignment := entry.stackAligned
  omega

theorem header_branch {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (ready : HeaderReady p s t base) :
    BodyReplay base (link s) t [event base 33]
      (childState base 33 t (headerTarget base) (afterHeader base)) := by
  apply direct_call entry ready.cursor (-8010#21) rfl
  · change base + 90#64 + (-8010#64) = base - 7920#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · change base + 90#64 + 4#64 = base + 94#64
    rw [BitVec.add_assoc]
    rfl
  · exact halfword_aligned_of_toNat _ (by have := header_align entry; omega)

theorem copy_branch {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (ready : Cursor p s base 38 t) :
    BodyReplay base (link s) t [event base 38]
      (childState base 38 t (copyTarget base) (afterCopy base)) := by
  apply direct_call entry ready (-8250#21) rfl
  · change base + 106#64 + (-8250#64) = base - 8144#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · change base + 106#64 + 4#64 = base + 110#64
    rw [BitVec.add_assoc]
    rfl
  · exact halfword_aligned_of_toNat _ (by have := copy_align entry; omega)

theorem offset_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off : Nat) (within : off < 152) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have valid := entry.callerValid
  change base.toNat + 152 ≤ 2^64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem caller_contains {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off : Nat) (within : off < 152) :
    (callerCode base).Contains (base + BitVec.ofNat 64 off) := by
  change base.toNat ≤ (base + BitVec.ofNat 64 off).toNat ∧
    (base + BitVec.ofNat 64 off).toNat < base.toNat + 152
  rw [offset_nat entry off within]
  omega

end Discv5.MsgFinish.RISCV64
