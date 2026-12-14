import ImportedProofs.Discv5ChallengeNew.RISCV64.CallSchedule

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (saveLocations SamePermission KeepsEager sameExec)
open Discv5.Random.RISCV64 (permission_canRead permission_canWrite)

structure StageResources (linked : LinkedImage) (initial current : CPU) : Prop where
  permits : SamePermission initial current
  eager : KeepsEager initial.mem current.mem
  readOnly : ∀ a, InLoans (readLoans linked initial) a → current.mem.read8 a = initial.mem.read8 a

theorem StageResources.loaded {layout ordinary p linked s m t}
    (entry : Entry layout ordinary p linked s m) (current : StageResources linked s t) :
    WrapperLoaded (wrappedAddress linked) t.mem := by
  intro i fits
  have loan : InLoans (codeLoans linked) (wrappedAddress linked + BitVec.ofNat 64 i) :=
    loanAt (r := ⟨wrappedAddress linked, 220⟩) (by simp [codeLoans])
      (code_geometry linked).1 (by rw [image_length] at fits; change i < 220; omega)
  obtain ⟨region, present, within⟩ := loan
  exact (current.readOnly _ ⟨region, by simp [readLoans, present], within⟩).trans (entry.loaded i fits)

theorem StageResources.exec {layout ordinary p linked s m t}
    (entry : Entry layout ordinary p linked s m) (current : StageResources linked s t) :
    t.mem.canExec (wrappedAddress linked) 220 = true :=
  (sameExec current.permits _ _).trans entry.executable

theorem original_access {layout ordinary p linked s m t}
    (entry : Entry layout ordinary p linked s m) (current : StageResources linked s t)
    (a : Addr) (w : Width) (alignment : a.toNat % w.bytes = 0)
    (span : ∀ i < w.bytes, InLoans (readLoans linked s ++ [wholeStack s, counter s]) (a + BitVec.ofNat 64 i)) :
    (Access.read a w).permitted t.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  exact ⟨alignment, permission_canRead current.permits current.eager _ _
    (read_span _ _ _ (fun i within => entry.canRead _ (span i within)))⟩

theorem updated_access {layout ordinary p linked s m t}
    (entry : Entry layout ordinary p linked s m) (current : StageResources linked s t)
    (a : Addr) (w : Width) (alignment : a.toNat % w.bytes = 0)
    (span : ∀ i < w.bytes, InLoans (writeLoans s) (a + BitVec.ofNat 64 i)) :
    (Access.write a w).permitted t.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  exact ⟨alignment, (permission_canWrite current.permits _ _).trans
    (write_span _ _ _ (fun i within => entry.canWrite _ (span i within)))⟩

attribute [local irreducible] restoreOps

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem save_frame_retained {s t : CPU} (stackReg : t.reg 2 = frame s)
    (saved : ∀ slot ∈ saveLocations, t.mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1)
    (retAddressEven : (s.reg 1).toNat % 2 = 0) :
    let out := (⟨.ret, 2⟩ : Instruction).step (run restoreOps t)
    out.reg 2 = s.reg 2 ∧ out.pc = s.reg 1 ∧ out.mem = t.mem := by
  dsimp only
  obtain ⟨r1, _, _, _, _, _, _, _, _, _, _, _, _, sp, mem⟩ := restore_effect t
  have back : (run restoreOps t).reg 1 = s.reg 1 := by
    rw [r1, stackReg]
    have included : (1#5, 0) ∈ saveLocations := by decide +kernel
    have known := saved _ included
    change t.mem.read64 (frame s + (0 : Addr)) = s.reg 1 at known
    exact known
  have pop : (run restoreOps t).reg 2 = s.reg 2 := by
    rw [sp, stackReg, frame, BitVec.add_assoc]
    have cancel : ((-112 : Addr) + 112) = 0 := by decide
    rw [cancel]
    exact BitVec.add_zero _
  refine ⟨?_, ?_, ?_⟩
  · exact pop
  · change (run restoreOps t).reg 1 &&& (~~~(1#64)) = s.reg 1
    rw [back]
    exact Discv5.Reseed.RISCV64.return_alignment _ retAddressEven
  · exact mem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem restore_registers {s t : CPU} (stackReg : t.reg 2 = frame s)
    (saved : ∀ slot ∈ saveLocations, t.mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1) :
    ∀ x ∈ saveLocations, ((⟨.ret, 2⟩ : Instruction).step (run restoreOps t)).reg x.1 = s.reg x.1 := by
  intro x member
  have original := saved x member
  have effects := restore_effect t
  change (run restoreOps t).reg x.1 = s.reg x.1
  simp only [saveLocations, Discv5.Reseed.RISCV64.savedRegisters, List.zipIdx_cons,
    List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals
    rw [← original, ← stackReg]
    tauto

theorem restore_permissions {layout ordinary p linked s m t}
    (entry : Entry layout ordinary p linked s m) (current : StageResources linked s t)
    (stackReg : t.reg 2 = frame s) :
    ∀ a ∈ dataTrace (restoreBlock.filterMap Discv5.Random.RISCV64.projectedInstruction) t,
      a.permitted t.mem = true := by
  obtain ⟨_, valid, aligned, contained⟩ := stack_geometry entry.stackDepth entry.stackAligned
  have same : dataTrace (restoreBlock.filterMap Discv5.Random.RISCV64.projectedInstruction) t =
      saveLocations.map (fun r => Access.read (t.reg 2 + BitVec.ofNat 64 r.2) .double) := by
    rw [restore_accesses]
    rfl
  rw [same]
  intro a member
  obtain ⟨whereAt, retained, rfl⟩ := List.mem_map.mp member
  obtain ⟨size, offsetAlignment⟩ := save_locations_fit whereAt retained
  rw [stackReg]
  apply original_access entry current
  · have fit : (frame s).toNat + 112 ≤ 2^64 := valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : whereAt.2 < 2^64),
      Nat.mod_eq_of_lt (by omega : (frame s).toNat + whereAt.2 < 2^64)]
    change _ % 8 = 0
    omega
  · intro i within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨wholeStack s, by simp, contained _ ?_⟩
    apply Discv5.Model.ByteEqual.RISCV64.region_contains_offset (saveStack s) valid
    change i < 8 at within
    change _ < 112
    omega

theorem suffix_replay {layout ordinary p linked s m t}
    (entry : Entry layout ordinary p linked s m) (current : StageResources linked s t)
    (stackReg : t.reg 2 = frame s) (pc : t.pc = wrappedAddress linked + 188#64) :
    let restored := execBlock restoreBlock t
    let out := (⟨.ret, 2⟩ : Instruction).step restored
    LocalPath (wrappedAddress linked) t ((restoreBlock.map (·.instr)) ++ [returnSite.instr])
      (fetchData restoreBlock t ++ Discv5.Reseed.RISCV64.fetchGranules restored.pc 2) out := by
  obtain ⟨fit, alignment⟩ := code_geometry linked
  obtain ⟨restored, finish, loaded, executable⟩ := linear_replay block_spans.2.2.2.2.2.2.2.2.2
    (fun _ member => member_slice member) fit alignment pc (current.loaded entry) (current.exec entry)
    (restore_permissions entry current stackReg)
  exact restored.append (return_path fit alignment finish loaded executable)

end Discv5.ChallengeNew.RISCV64
