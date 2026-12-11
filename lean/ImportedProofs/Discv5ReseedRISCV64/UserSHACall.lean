import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath

namespace Discv5.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Abstract permissions stay fixed throughout the native SHA call. -/
def SamePermission (initial current : CPU) : Prop :=
  ∀ p, initial.mem.perm p = current.mem.perm p

theorem step_keeps_permissions (i : Instruction) (s : CPU) : SamePermission s (i.step s) := by
  intro p
  symm
  rcases i with ⟨op, bytes⟩
  cases op
  case store w src r off => cases w <;>
    simp [Instruction.step, Width.store, Arm64.Memory.write32, Arm64.Memory.write64]
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

/-- The grants describe individual translated memory-system effects. They
remain valid under stable platform registers and RAM projection. -/
structure VirtualSHAPlatform (layout : TranslatedMemory) (entered : RegisterMachine) (initial : CPU) : Prop where
  decode : ∀ m, SystemRegistersAgree entered m → UserDecodeProfile m
  ram : ∀ m s, SystemRegistersAgree entered m → SamePermission initial s → RAMFrame layout.owned entered m → VirtualState layout m s →
    FetchAuthority layout m s ∧
      ∀ (width : Nat), VirtualData layout (setNextPC m (s.advance width).pc) s

theorem VirtualSHAPlatform.rebase {layout : TranslatedMemory}
    {initial child : CPU} {m called : RegisterMachine}
    (platform : VirtualSHAPlatform layout m initial)
    (system : SystemRegistersAgree m called) (permissions : SamePermission initial child)
    (frame : RAMFrame layout.owned m called) : VirtualSHAPlatform layout called child :=
  ⟨fun state agree => platform.decode state (system.trans agree),
    fun state cpu sys permission bytes view =>
      platform.ram state cpu (system.trans sys) (fun a => (permissions a).trans (permission a))
        (frame.trans bytes) view⟩

theorem execution_keeps_permissions {base : Addr} {s out : CPU} {code : List Instruction}
    (path : ImageExecution base s code out) : SamePermission s out := by
  induction path with
  | nil => exact fun _ => rfl
  | @cons s out i tail decoded last rest ih =>
    exact fun p => (step_keeps_permissions i s p).trans (ih p)

theorem runVirtualImage {layout : TranslatedMemory} {base : Addr} {s out : CPU}
    {code : List Instruction} {entryMachine m : RegisterMachine} {initial : CPU}
    (path : ImageExecution base s code out) (perms : PermittedPath base s code)
    (hasReturn : ∃ i ∈ code, i.op = .ret)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64) (aligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    (profile : VirtualSHAPlatform layout entryMachine initial)
    (ready : SystemRegistersAgree entryMachine m) (permissions : SamePermission initial s)
    (owned : RAMFrame layout.owned entryMachine m) (view : VirtualState layout m s) :
    ∃ final, (runToReturn code.length).run m = .ok true final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame layout.owned m final := by
  induction path generalizing m with
  | nil => simp at hasReturn
  | @cons s out i tail decoded last rest ih =>
    cases perms with
    | cons loaded allowed tailPerms =>
      obtain ⟨fetch, data⟩ := profile.ram m s ready permissions owned view
      have nextProfile := profile.decode _ (ready.trans (SystemRegistersAgree.setNextPC m (s.advance i.bytes).pc))
      obtain ⟨ast,after,step,form,lastView,stable,framed,_⟩ := virtualSHAstep view (profile.decode _ ready)
        nextProfile fetch (data _) loaded decoded boundary fits aligned executable allowed
      simp only [List.length_cons, runToReturn, run_bind, step]
      by_cases returns : i.op = .ret
      · have noTail := last returns
        subst tail
        cases rest
        exact ⟨after,by simp [form, returns],lastView,stable,framed⟩
      · have nextBoundary := (sha_site boundary decoded).2 _ (step_offset returns)
        obtain ⟨a,ha,key⟩ := hasReturn
        have tailRet : ∃ a ∈ tail, a.op = .ret :=
          ⟨a, (List.mem_cons.mp ha).resolve_left (fun h => returns (h ▸ key)), key⟩
        obtain ⟨final,ran,endView,endStable,endFrame⟩ := ih tailPerms tailRet
          ((permitted_step_exec i s _ _).trans executable) nextBoundary (ready.trans stable)
          (fun p => (permissions p).trans (step_keeps_permissions i s p)) (owned.trans framed) lastView
        exact ⟨final,by simpa [form, returns] using ran,endView,stable.trans endStable,framed.trans endFrame⟩

theorem userSHA {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent)
    (fetchTail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true)
    (platform : VirtualSHAPlatform layout m s) (view : VirtualState layout m s) :
    ∃ final out, (runToReturn (callSteps message.bytes.size)).run m = .ok true final ∧
      VirtualState layout final out ∧ CallResult s out message ∧ FrameResult s out ∧
      SystemRegistersAgree m final ∧ RAMFrame layout.owned m final ∧ SamePermission s out := by
  obtain ⟨out,path,perms,result,frame⟩ := sha_call_path entry
  have start : (s.pc-base).toNat ∈ shaStarts := by simpa [entry.pc] using sha_entry_boundary
  have executable : s.mem.canExec base (codeEnd + 2) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) base (codeEnd + 2)).mpr
    intro j within
    by_cases text : j < codeEnd
    · exact (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) base codeEnd).mp entry.textExecute j text
    · have rest := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x)
        (base + BitVec.ofNat 64 codeEnd) 2).mp fetchTail (j-codeEnd) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : codeEnd ≤ j)] at rest
      exact rest
  obtain ⟨final,ran,agree,stable,framed⟩ := runVirtualImage path perms (call_has_return _) entry.imageValid
    entry.imageAligned executable start platform (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) view
  rw [call_instruction_count] at ran
  exact ⟨final,out,ran,agree,result,frame,stable,framed,execution_keeps_permissions path⟩

end Discv5.Reseed.RISCV64
