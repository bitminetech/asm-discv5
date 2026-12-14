import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomSHA
import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (keyAccess run_eager)
open Discv5.Random.RISCV64 (entered entry_registers wholeFrame localFrame stack_region_inside prepareAccesses
  permission_canRead permission_canWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128GCMAD.RISCV64 (Readable Writable)
open Discv5.MessageDecrypt.RISCV64 (childView child_readable child_writable)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxHeartbeats 1600000 in
theorem random_prepare_granted {layout ordinary p linked initial machine current}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (sp : current.reg 2 = frame initial)
    (root : current.reg 10 = cpuRoot initial) (alignedRoot : (cpuRoot initial).toNat % 8 = 0) :
    let opened := entered linked (childView (randomScope linked initial current) current)
    ∀ a ∈ prepareAccesses opened, a.permitted opened.mem = true := by
  let child := childView (randomScope linked initial current) current
  let opened := entered linked child
  have sameStack : (entered linked current).reg 2 = opened.reg 2 :=
    (entry_registers linked current).1.trans (entry_registers linked child).1.symm
  have openedSP : opened.reg 2 = Discv5.Reseed.RISCV64.frame current := (entry_registers linked child).1
  have openedRoot : opened.reg 9 = cpuRoot initial :=
    (show opened.reg 9 = current.reg 10 from (entry_registers linked child).2.1).trans root
  have ⟨_, bottom, top, aligned⟩ := random_stack_positions entry.stackDepth entry.stackAligned sp
  rw [← openedSP] at bottom top aligned
  have perms : Discv5.Reseed.RISCV64.SamePermission child opened := run_keeps_permissions _ _
  have eager : Discv5.Reseed.RISCV64.KeepsEager child.mem opened.mem := run_eager _ _
  have stack : wholeFrame (entered linked current) = wholeFrame opened := by unfold wholeFrame; rw [sameStack]
  have frameLoan := random_stack_permissions entry resources sp
  have saved (offset : Nat) (room : offset + 8 ≤ 208) (even : (BitVec.ofNat 64 offset).toNat % 8 = 0) :
      (Access.write (opened.reg 2 + BitVec.ofNat 64 offset) .double).permitted opened.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned_add (by decide) (by omega) even, (permission_canWrite perms _ _).trans (write_span _ _ _ ?_)⟩
    intro i within
    apply frameLoan.writes
    rw [stack]
    apply stack_region_inside opened bottom
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (localFrame opened) top _ (by change offset + i < 208; omega)
  let key : Crypto.Baseline.Region := ⟨cpuRoot initial + 112#64, 32⟩
  let ctr : Crypto.Baseline.Region := ⟨cpuRoot initial + 144#64, 8⟩
  have keyFit : key.Valid := entry.inputFits (randomKey initial) (by simp [dataLoans])
  have ctrFit : ctr.Valid := entry.counterFits
  have keyRead : Readable current.mem key := by
    refine ⟨keyFit, ?_⟩
    intro a inside
    exact permission_canRead resources.permits resources.eager a 1
      (entry.canRead a ⟨randomKey initial, by simp [readLoans, dataLoans], inside⟩)
  have ctrRight : Writable current.mem ctr := by
    refine ⟨⟨ctrFit, ?_⟩, ?_⟩
    · intro a inside
      exact permission_canRead resources.permits resources.eager a 1
        (entry.canRead a ⟨counter initial, by simp, inside⟩)
    · intro a inside
      exact (permission_canWrite resources.permits _ _).trans
        (entry.canWrite a ⟨counter initial, by simp [writeLoans], inside⟩)
  have keyHeld : Readable child.mem key := child_readable keyRead fun a inside =>
    Or.inl ⟨randomKey initial, by simp [readLoans, dataLoans], inside⟩
  have ctrHeld : Writable child.mem ctr := child_writable ctrRight fun a inside =>
    Or.inr (Or.inl (by
      have reg : (entered linked current).reg 9 = current.reg 10 := (entry_registers linked current).2.1
      unfold Discv5.Random.RISCV64.counterRegion
      rw [reg, root]
      exact inside))
  have keyReadWord (offset : Nat) (fits : offset + 8 ≤ 32)
      (even : (BitVec.ofNat 64 (112 + offset)).toNat % 8 = 0) :
      (Access.read (opened.reg 9 + BitVec.ofNat 64 (112 + offset)) .double).permitted opened.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    rw [openedRoot]
    refine ⟨aligned_add (by decide) alignedRoot even, permission_canRead perms eager _ _ (read_span _ _ _ ?_)⟩
    intro i within
    apply keyHeld.bytes
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 offset), ← BitVec.ofNat_add]
    exact caller_region_contains_offset key keyFit _ (by change offset + i < 32; omega)
  have counterRead : (Access.read (opened.reg 9 + 144#64) .double).permitted opened.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    rw [openedRoot]
    refine ⟨aligned_add (by decide) alignedRoot (by decide), permission_canRead perms eager _ _ (read_span _ _ _ ?_)⟩
    intro i within
    exact ctrHeld.toReadable.bytes _ (caller_region_contains_offset ctr ctrFit i within)
  have counterWrite : (Access.write (opened.reg 9 + 144#64) .double).permitted opened.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    rw [openedRoot]
    refine ⟨aligned_add (by decide) alignedRoot (by decide), (permission_canWrite perms _ _).trans (write_span _ _ _ ?_)⟩
    intro i within
    exact ctrHeld.writes _ (caller_region_contains_offset ctr ctrFit i within)
  change ∀ a ∈ prepareAccesses opened, a.permitted opened.mem = true
  intro a member
  simp only [prepareAccesses, keyAccess, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact saved 112 (by decide) (by decide)
  · exact saved 120 (by decide) (by decide)
  · exact saved 128 (by decide) (by decide)
  · exact keyReadWord 0 (by decide) (by decide)
  · exact saved 136 (by decide) (by decide)
  · exact keyReadWord 8 (by decide) (by decide)
  · exact saved 144 (by decide) (by decide)
  · exact keyReadWord 16 (by decide) (by decide)
  · exact saved 152 (by decide) (by decide)
  · exact keyReadWord 24 (by decide) (by decide)
  · exact saved 160 (by decide) (by decide)
  · exact counterRead
  · exact saved 168 (by decide) (by decide)
  · exact counterWrite

end Discv5.ChallengeNew.RISCV64
