import ImportedProofs.Discv5SendWhoareyouRISCV64.Execution

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

open Crypto.AES128CTR.RISCV64
open Crypto.Poly1305.RISCV64 (PublicFlow)
open EthLibPacket.Networking.Discv5 (maskingKey)
variable {h k : CPU} {other : Challenge}

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  scratch : s.reg 10#5 = t.reg 10#5
  record : s.reg 11#5 = t.reg 11#5
  queue : queuePointer s = queuePointer t
  used : queueUsed s = queueUsed t

theorem SamePublic.refl (s : CPU) : SamePublic s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem SamePublic.copy (pub : SamePublic s t) (g : Program) (seg : CopySegment) :
    copyEvents g seg s = copyEvents g seg t := by
  unfold copyEvents
  cases seg <;> simp only [CopySegment.target, CopySegment.source, slice, Discv5.SendWhoareyou.RISCV64.scratch, challengeSlot,
    pub.scratch, pub.record]

theorem HeaderSite.args (a : HeaderSite g s h challenge) (b : HeaderSite g t k other)
    (pub : SamePublic s t) : PublicFlow Fragment.mask.publicInputs h k := by
  refine ⟨a.pc.trans b.pc.symm, ?_⟩
  intro r hit
  simp only [Fragment.publicInputs, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reg_zero, reg_zero]
  · exact a.sp.trans ((congrArg (· - 112#64) pub.stack).trans b.sp.symm)
  · exact a.prepared.record.trans (pub.record.trans b.prepared.record.symm)
  · exact a.prepared.work.trans ((show (headerListRegion s).base = (headerListRegion t).base by
      simp only [headerListRegion, pub.scratch]).trans b.prepared.work.symm)
  · exact a.prepared.destination.trans
      ((show (maskListRegion s).base = (maskListRegion t).base by
        simp only [maskListRegion, pub.scratch]).trans b.prepared.destination.symm)
  · exact a.ctx.trans (pub.scratch.trans b.ctx.symm)

theorem HeaderSite.offset (a : HeaderSite g s h challenge) :
    (maskCPU g h).mem.read64 ((maskCPU g h).reg 12#5 + 8#64) = 24#64 := by
  have mem : (maskCPU g h).mem = h.mem := (mask_arguments h).2.2.2.2.2
  have arg : (maskCPU g h).reg 12#5 = (headerListRegion s).base :=
    (Callee.ctr.non_link_reg g.binary g.base _ 12#5 (by decide)).trans
      ((mask_arguments h).2.2.2.1.trans a.prepared.work)
  rw [mem, arg]
  exact a.prepared.offset

theorem HeaderSite.encoded (a : HeaderSite g s h challenge) :
    MaskEncoding (maskCPU g h) challenge :=
  Callee.mask_encoding _ _ a.prepared.encoding

theorem HeaderSite.grants (a : HeaderSite g s h challenge) :
    WrapperSuccessAccess (maskCPU g h) (maskingKey challenge.peer) :=
  wrapper_success_access_of_regions _ _ a.loan.regions _
    (ctr_resumes g.binary g.base (Fragment.mask.run h)).1 a.loan.aligned
    a.encoded.room a.encoded.key a.loan.literals

theorem HeaderSite.visible (a : HeaderSite g s h challenge) (b : HeaderSite g t k other)
    (pub : SamePublic s t) : WrapperPublic (maskCPU g h) (maskCPU g k) := by
  have args := Fragment.public_outputs (fragment := .mask) (by intro bad; cases bad) (a.args b pub)
  refine ⟨⟨rfl, ?_⟩, a.encoded.capacity.trans b.encoded.capacity.symm,
    a.encoded.count.trans b.encoded.count.symm, a.offset.trans b.offset.symm⟩
  intro r hit
  have sub : ∀ r ∈ wrapperPublicRegisters, r ≠ 1#5 ∧ r ∈ Fragment.mask.publicOutputs :=
    by decide +kernel
  obtain ⟨otherReg, arg⟩ := sub r hit
  exact (Callee.ctr.non_link_reg g.binary g.base _ r otherReg).trans
    ((args.regs r arg).trans (Callee.ctr.non_link_reg g.binary g.base _ r otherReg).symm)

theorem HeaderSite.same (a : HeaderSite g s h challenge) (b : HeaderSite g t k other)
    (pub : SamePublic s t) :
    wrapperSuccessEvents (maskCPU g h) = wrapperSuccessEvents (maskCPU g k) :=
  mask_public_trace (a.visible b pub) (ctr_resumes g.binary g.base (Fragment.mask.run h)).1
    a.loan.aligned a.encoded b.encoded a.grants b.grants

theorem front_public {u v : FrontTrace} (pub : SamePublic s t)
    (a : FrontShape g s challenge u) (b : FrontShape g t other v) : u = v := by
  obtain ⟨h, left, setup, copied, packed, aes⟩ := a
  obtain ⟨k, right, setup', copied', packed', aes'⟩ := b
  have pre : PublicFlow Fragment.header.publicInputs s t := by
    refine ⟨pub.pc, ?_⟩
    intro r hit
    simp only [Fragment.publicInputs, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact pub.stack
    · exact pub.scratch
    · exact pub.record
  have sameSetup := setup.trans ((Fragment.header.public_trace pre).trans setup'.symm)
  have sameCopy := copied.trans ((pub.copy g .header).trans copied'.symm)
  have sameArgs := packed.trans ((Fragment.mask.public_trace (left.args right pub)).trans packed'.symm)
  have sameAES := aes.trans ((left.same right pub).trans aes'.symm)
  cases u; cases v
  simp only [FrontTrace.mk.injEq]
  exact ⟨sameSetup, sameCopy, sameArgs, sameAES⟩

end Discv5.SendWhoareyou.RISCV64
