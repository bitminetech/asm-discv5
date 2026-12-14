import ImportedProofs.Discv5ChallengeNew.RISCV64.Calls
import ImportedProofs.Discv5RandomRISCV64.CopyCompletion

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement Entry Call Kept pointer sourcePointer output outputBacking link codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite CopyPeerAuthority ScheduledCopyPath
  SamePermission NativeEffects projectedCPU projectedMemory projected_reg projected_permissions_rwx
  copy_virtual_state copy_output_cell copy_preserved_cell copy_system_stable applyHistory applyHistory_view
  applyHistory_system applyHistory_frame frame_widen)

structure CopyGrant (layout : TranslatedMemory) (p : Placement) (base : Addr) (m : RegisterMachine) : Prop where
  entry : Entry p base m
  mapped : ∀ a, p.physical a = layout.backing a
  sourceSeen : ∀ i < (output m).size, layout.observed (sourcePointer m + BitVec.ofNat 64 i)
  targetSeen : ∀ i < (output m).size, layout.observed (pointer m + BitVec.ofNat 64 i)
  exclusive : ∀ i < (output m).size, ∀ q, layout.observed q →
    layout.backing q = layout.backing (pointer m + BitVec.ofNat 64 i) → q = pointer m + BitVec.ofNat 64 i
  owned : ∀ a, outputBacking p m a.toNat → layout.owned a

noncomputable def copyResult (layout : TranslatedMemory) (original : CPU) (out : RegisterMachine) : CPU :=
  projectedCPU out (projectedMemory layout out original.mem)

structure CopyEffect (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  advanced : out.reg 10 = s.reg 10 + BitVec.ofNat 64 (s.reg 12).toNat
  bytes : ∀ i < (s.reg 12).toNat,
    out.mem.read8 (s.reg 10 + BitVec.ofNat 64 i) = s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i)
  outside : ∀ a, (∀ i < (s.reg 12).toNat, a ≠ s.reg 10 + BitVec.ofNat 64 i) →
    out.mem.read8 a = s.mem.read8 a
  permits : SamePermission s out

theorem copy_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine} {s : CPU}
    (grant : CopyGrant layout p base m) (view : VirtualState layout m s)
    (peerPermits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p base m peer)
    (ownedOrdinary : ∀ a, layout.owned a → ordinary a)
    (peers : List (Option (PeerWrite layout ordinary))) (length : peers.length = 7 * (s.reg 12).toNat + 2) :
    ∃ out peerFinal events, Call base m out events ∧
      ScheduledCopyPath layout ordinary base m peers events peerFinal ∧
      VirtualState layout peerFinal (copyResult layout s out) ∧
      CopyEffect s (copyResult layout s out) ∧ Kept m out ∧ out.regs = peerFinal.regs ∧
      SystemRegistersAgree m peerFinal ∧ RAMFrame ordinary m peerFinal ∧
      peerFinal = applyHistory peers.reverse out ∧
      events = Discv5.Copy.RISCV64.publicTrace base (output m).size (pointer m) (sourcePointer m) := by
  obtain ⟨dst, src, count, resume⟩ := Discv5.Random.RISCV64.native_copy_registers view
  rw [← count] at length
  obtain ⟨out, final, events, call, scheduled, publicEvents, kept, pc, peerOut, regs, cursor, _, frame⟩ :=
    Discv5.Random.RISCV64.scheduled_output_copy grant.entry grant.owned peerPermits peers length
  have serial := copy_virtual_state grant.entry call view
  refine ⟨out, final, events, call, scheduled, peerOut.symm ▸ applyHistory_view _ serial,
    ⟨?_, ?_, ?_, ?_, ?_⟩, kept, regs.symm, ?_, ?_, peerOut, publicEvents⟩
  · change (out.regs.get? .PC).getD 0 = _
    rw [pc, resume]
    rfl
  · unfold copyResult
    rw [projected_reg]
    change ((out.regs.get? .x10).map id).getD 0 = _
    rw [← regs, cursor, dst, count]
    rfl
  · intro i within
    rw [← dst, ← src]
    exact copy_output_cell grant.entry call view grant.mapped i (count.symm ▸ within)
      (grant.targetSeen i (count.symm ▸ within)) (grant.sourceSeen i (count.symm ▸ within))
  · intro a outside
    classical
    by_cases seen : layout.observed a
    · apply copy_preserved_cell grant.entry call view a
      rintro ⟨i, within, sameAddress⟩
      rw [grant.mapped] at sameAddress
      exact outside i (count ▸ within) (dst ▸ grant.exclusive i within a seen (BitVec.eq_of_toNat_eq sameAddress))
    · simp [copyResult, projectedCPU, projectedMemory, Arm64.Memory.read8, seen]
  · intro a
    exact (projected_permissions_rwx layout out s.mem a).symm
  · rw [peerOut]
    exact (copy_system_stable kept).trans (applyHistory_system _ _)
  · rw [peerOut]
    exact (frame_widen frame ownedOrdinary).trans (applyHistory_frame _ _)

end Discv5.ChallengeNew.RISCV64
