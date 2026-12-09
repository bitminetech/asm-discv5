import Proofs.Discv5EntrySetRISCV64Control
import Proofs.Discv5EntrySetRISCV64Copy

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement jump_link put_replace)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def enterCopy (base : Address) (offset : Nat) (s : Machine) : Machine :=
  put (put (put s .nextPC (copyPC base)) .x1 (resumePC base offset)) .PC (copyPC base)

theorem enter_copy {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) (imm : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (size : (siteAt i).encoding.width = 4)
    (edge : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -4464#64)
    (halfword : Sail.BitVec.access (copyPC base) 0 = 0#1) :
    let u := enterCopy base (siteAt i).offset t
    Replay base (link s) t [observation t base i] u ∧
      Frame p s u ∧ u.regs.get? .PC = some (copyPC base) ∧
      u.regs.get? .x1 = some (resumePC base (siteAt i).offset) ∧ u.mem = t.mem := by
  let ready := prepared base i t
  let resume := resumePC base (siteAt i).offset
  let child := copyPC base
  have preparedFrame := frame.put .nextPC (fallPC base i) rfl
  have preservedPC : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have continuation : fallPC base i = resume := by
    unfold fallPC sitePC resume
    rw [size, address_offset]
    rfl
  have fall : ready.regs.get? .nextPC = some resume := (read_put _ _ _).trans (congrArg some continuation)
  have address : sitePC base i + imm.signExtend 64 = child := by
    unfold sitePC child copyPC
    rw [BitVec.add_assoc, edge, BitVec.sub_eq_add_neg]
  have effect := jump_link imm (sitePC base i) resume preservedPC fall
    (address.symm ▸ halfword) (entry.platform.profile ready preparedFrame.stable.1).1
  rw [address] at effect
  let changed := put (put t .nextPC child) .x1 resume
  have executed : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) changed := by
    rw [opcode]
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (imm, .Regidx 1))).run ready = _
    rw [effect]
    unfold changed ready prepared
    rw [put_replace]
  have next : changed.regs.get? .nextPC = some child :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨retire_at i entry frame pc executed next,
    ((frame.put .nextPC child rfl).put .x1 resume rfl).put .PC child rfl,
    read_put _ _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), rfl⟩


theorem copy_halfword {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Sail.BitVec.access (copyPC base) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have aligned := entry.copyAlignment
  omega

theorem resume_inside {p : Placement} {s : Machine} {base : Address} {offset : Nat}
    (entry : Entry p s base) (linked : offset ∈ callOffsets) :
    (callerCode base).Contains (resumePC base offset) := by
  have bound : offset + 4 + 1 ≤ 256 := by simp [callOffsets] at linked; omega
  have span := body_span (entry.textValid (callerCode base) (by simp [text])) (off := offset+4) (width := 1) bound
  simpa [resumePC] using span 0 (by decide)

theorem resume_halfword {p : Placement} {s : Machine} {base : Address} {offset : Nat}
    (entry : Entry p s base) (linked : offset ∈ callOffsets) :
    (resumePC base offset).toNat % 2 = 0 := by
  have bound : offset + 4 < 256 := by simp [callOffsets] at linked; omega
  have even : (offset + 4) % 2 = 0 := by simp [callOffsets] at linked; omega
  have valid := entry.textValid (callerCode base) (by simp [text])
  change base.toNat + 256 ≤ 2^64 at valid
  unfold resumePC
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show offset + 4 < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (offset + 4) < 2^64 by omega)]
  have aligned := entry.alignment
  omega

theorem resume_executable {p : Placement} {s : Machine} {base : Address} {offset : Nat}
    (entry : Entry p s base) (linked : offset ∈ callOffsets) : p.executable (resumePC base offset) :=
  (entry.platform.execGrant _ ⟨callerCode base, by simp [text], resume_inside entry linked⟩).1

theorem resume_away {p : Placement} {s : Machine} {base : Address} {offset : Nat}
    (entry : Entry p s base) (linked : offset ∈ callOffsets) :
    ¬(copyCode base).Contains (resumePC base offset) := by
  intro inCopy
  exact entry.textDisjoint _ (resume_inside entry linked) inCopy

theorem copy_away_link {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    copyPC base ≠ link s := by
  intro equal
  apply entry.linkOutside
  rw [← equal]
  refine ⟨copyCode base, by simp [text], ?_⟩
  change (copyPC base).toNat ≤ (copyPC base).toNat ∧
    (copyPC base).toNat < (copyPC base).toNat + Discv5.Copy.Image.riscv64.length
  constructor
  · omega
  · have size : 0 < Discv5.Copy.Image.riscv64.length := by decide
    omega


/-- Invoke the checked linked copy from an actual caller JAL instruction. -/
theorem Cursor.invokeCopy {p : Placement} {initial s : Machine} {base src dst : Address}
    {i j : SiteIndex} {offset n : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (c : Cursor p initial base i s) (linked : offset ∈ callOffsets)
    (siteOffset : (siteAt i).offset = offset) (imm : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (imm, .Regidx 1)) (width : (siteAt i).encoding.width = 4)
    (edge : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -4464#64)
    (next : (siteAt j).offset = offset + 4)
    (toReg : s.regs.get? .x10 = some dst) (fromReg : s.regs.get? .x11 = some src)
    (sizeReg : s.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (nFit : n < 2^64) (srcFit : (⟨src,n⟩ : Region).Valid) (dstFit : (⟨dst,n⟩ : Region).Valid)
    (separate : (⟨src,n⟩ : Region).Disjoint ⟨dst,n⟩)
    (reads : ∀ a, (⟨src,n⟩ : Region).Contains a → Readable initial a)
    (writes : ∀ a, (⟨dst,n⟩ : Region).Contains a → Writable initial a) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base j t ∧
      CopyEffect p initial (enterCopy base offset s) t src dst n ∧ trace.length = 7*n+3 := by
  have step := enter_copy entry c.frame i c.pc imm opcode width edge (copy_halfword entry)
  rw [siteOffset] at step
  obtain ⟨run,frame,pc,ret,mem⟩ := step
  let before := enterCopy base offset s
  have dstReg : before.regs.get? .x10 = some dst := by simpa [before,enterCopy,read_put_other] using toReg
  have srcReg : before.regs.get? .x11 = some src := by simpa [before,enterCopy,read_put_other] using fromReg
  have countReg : before.regs.get? .x12 = some (BitVec.ofNat 64 n) := by
    simpa [before,enterCopy,read_put_other] using sizeReg
  have stackReg : before.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack initial).base := by
    simpa [before,enterCopy,read_put_other] using c.stack
  obtain ⟨trace,t,call,returnPC,effect,length⟩ := run_copy_count entry checked frame linked
    (copy_away_link entry) (resume_executable entry linked) (resume_away entry linked)
    entry.copyAlignment (resume_halfword entry linked) pc dstReg srcReg countReg ret stackReg
    nFit srcFit dstFit separate reads writes
  have samePC : resumePC base offset = sitePC base j := by
    unfold resumePC sitePC
    rw [next]
  refine ⟨_,t,run.append call,⟨effect.frame,?_,effect.stack.trans stackReg⟩,effect,?_⟩
  · simpa [samePC] using returnPC
  · simp [List.length_append,length]

end Discv5.EntrySet.RISCV64
