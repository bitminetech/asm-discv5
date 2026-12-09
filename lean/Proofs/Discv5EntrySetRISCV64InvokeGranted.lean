import Proofs.Discv5EntrySetRISCV64Control
import Proofs.Discv5EntrySetRISCV64CopyGranted

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement jump_link put_replace)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem Cursor.invokeCopy_granted {p : Placement} {initial s : Machine} {base src dst : Address}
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
      CopyEffect p initial (enterCopy base offset s) t src dst n ∧ trace.length = 7*n+3 ∧ DataGrants p initial trace := by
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
  obtain ⟨trace,t,call,returnPC,effect,length,grants⟩ := run_copy_granted entry checked frame linked
    (copy_away_link entry) (resume_executable entry linked) (resume_away entry linked)
    entry.copyAlignment (resume_halfword entry linked) pc dstReg srcReg countReg ret stackReg
    nFit srcFit dstFit separate reads writes
  have samePC : resumePC base offset = sitePC base j := by
    unfold resumePC sitePC
    rw [next]
  refine ⟨_,t,run.append call,⟨effect.frame,?_,effect.stack.trans stackReg⟩,effect,?_,?_⟩
  · simpa [samePC] using returnPC
  · simp [List.length_append,length]
  · apply dataGrants_append ?_ grants
    apply dataGrants_single
    apply data_granted_no_access <;> simp [observation,observe,opcode]

end Discv5.EntrySet.RISCV64
