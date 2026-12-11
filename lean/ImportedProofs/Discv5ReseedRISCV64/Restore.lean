import ImportedProofs.Discv5ReseedRISCV64.AccessPlan
import ImportedProofs.Discv5ReseedRISCV64.Wrapper
import ImportedProofs.Discv5ReseedRISCV64.Slots

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

theorem restores_stack_not_written :
    ∀ a ∈ saveLocations, a.1 ≠ (2 : Reg) := by decide +kernel

theorem restores_return_complete (which : LinkedImage) :
    let final := restoreSites[14]'(by decide +kernel)
    final ∈ sites which ∧ final.offset = 118 ∧ scalarOp final.instr = some .ret ∧
      validOperands .ret = true := by
  dsimp only
  refine ⟨(fragment_members which).2.2 _ ?_, rfl, rfl, rfl⟩
  exact List.getElem_mem (n := 14) (by decide +kernel)

theorem restorePrefixOps :
    (restoreSites.take 14).filterMap projectedInstruction =
      saveLocations.map restoreInstruction ++ [⟨.addi 2 2 208, 2⟩] := by decide +kernel

theorem restore_prefix_memory (s : CPU) :
    (run ((restoreSites.take 14).filterMap projectedInstruction) s).mem = s.mem := by
  rw [restorePrefixOps, run_append]
  have go (l : List (Reg × Nat)) (s : CPU) :
      (run (l.map restoreInstruction) s).mem = s.mem := by
    induction l generalizing s with
    | nil => rfl
    | cons a tail ih =>
      rw [List.map_cons, run_cons, ih]
      rfl
  simp only [run_cons, show (∀ t : CPU, run [] t = t) from fun _ => rfl, Instruction.step, memory_put, memory_advance]
  exact go _ _

theorem restore_prefix_permissions {s : CPU}
    (aligned : (s.reg 2).toNat % 16 = 0)
    (granted : ∀ a ∈ saveLocations,
      s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true) :
    ∀ e ∈ dataTrace ((restoreSites.take 14).filterMap projectedInstruction) s,
      e.permitted s.mem = true := by
  rw [restorePrefixOps, dataTrace_append, stack_restore_trace _ _ restores_stack_not_written]
  change ∀ e ∈ (saveLocations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double)) ++ [],
    e.permitted s.mem = true
  intro e member
  rw [List.append_nil] at member
  obtain ⟨slot, saved, rfl⟩ := List.mem_map.mp member
  have legal : ∀ a ∈ saveLocations, a.2 < 2^64 ∧ a.2 % 8 = 0 := by decide +kernel
  obtain ⟨small, align⟩ := legal slot saved
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, granted slot saved⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

theorem nativeRestore {which : LinkedImage} {base : Addr} {s initial : CPU} {layout : TranslatedMemory}
    {m entered : RegisterMachine}
    (alignedStack : (s.reg 2).toNat % 16 = 0)
    (readSlots : ∀ a ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true)
    (view : VirtualState layout m s)
    (platform : VirtualSHAPlatform layout entered initial)
    (stable : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s)
    (framed : RAMFrame layout.owned entered m)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base (image which).length = true)
    (fit : base.toNat + (image which).length ≤ 2^64) (aligned : base.toNat % 4 = 0)
    (pc : s.pc = base + 90#64) :
    ∃ out, NativeLocalPath m (restoreSites.map (·.instr)) out ∧
      VirtualState layout out (run restoreOps s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out := by
  have order := fragment_offsets.2.2
  have access := LocalAccesses.of_trace order loaded executable
    (restore_prefix_permissions alignedStack readSlots)
  have member := (fragment_members which).2.2
  obtain ⟨path, endpoint⟩ := access.linear order
    (fun site seen => member site (List.mem_of_mem_take seen)) fit aligned pc
  obtain ⟨last, ran, agreement, system, frame⟩ :=
    path.native platform view stable permissions framed
  let restored := run ((restoreSites.take 14).filterMap projectedInstruction) s
  have samePermission (p : Addr) : initial.mem.perm p = restored.mem.perm p := by
    dsimp only [restored]
    rw [restore_prefix_memory]
    exact permissions p
  let tail := restoreSites[14]'(by decide +kernel)
  obtain ⟨lastMember, offset, projected, valid⟩ := restores_return_complete which
  have lastSite : restored.pc = base + BitVec.ofNat 64 tail.offset := by
    rw [show tail.offset = 118 from offset]
    exact endpoint
  have sameMemory : restored.mem = s.mem := restore_prefix_memory s
  have live : WrapperLoaded which base restored.mem := sameMemory.symm ▸ loaded
  have exec : restored.mem.canExec base (image which).length = true := sameMemory.symm ▸ executable
  have rest : LocalPath which base restored [tail] (run restoreOps s) := by
    obtain ⟨half, grant⟩ := localFetchPermissions lastMember lastSite fit aligned live exec
    have code : restoreOps = (restoreSites.take 14).filterMap projectedInstruction ++
        [⟨.ret, tail.encoding.width⟩] := by decide +kernel
    rw [code, run_append]
    exact .cons ⟨lastMember, lastSite, live, projected, grant, half, valid,
      fun _ absent => False.elim (List.not_mem_nil absent)⟩ (.nil _)
  obtain ⟨result,finalStep,after,doneSystem,doneFrame⟩ :=
    rest.native platform agreement (stable.trans system) samePermission (framed.trans frame)
  have joined {a b c : RegisterMachine} {left right : List instruction}
      (l : NativeLocalPath a left b) (r : NativeLocalPath b right c) :
      NativeLocalPath a (left ++ right) c := by
    induction l with
    | nil => exact r
    | cons one _ ih => exact .cons one (ih r)
  have encoded : restoreSites.map (·.instr) =
      (restoreSites.take 14).map (·.instr) ++ [tail.instr] := by rfl
  exact ⟨result, encoded ▸ joined ran finalStep, after, system.trans doneSystem,
    frame.trans doneFrame⟩

end Discv5.Reseed.RISCV64
