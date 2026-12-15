import Proofs.Discv5ShellReceiveMacOSX86ResolvedImports
import Proofs.Discv5ShellReceiveMacOSX86Native
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

def ImportDisjoint (base slot : Val) : Prop :=
  (∀ i ∈ intelImages, ∀ n < i.trampolineCode.length, ∀ byte < 8,
    rebaseAddress base i.trampoline + BitVec.ofNat 64 n ≠ slot + BitVec.ofNat 64 byte) ∧
  (∀ i ∈ intelImages, ∀ n < 8, ∀ byte < 8,
    rebaseAddress base i.pointerSlot + BitVec.ofNat 64 n ≠ slot + BitVec.ofNat 64 byte)

set_option maxRecDepth 6000 in
theorem invocation_transfer {base stop : Val} {exports : String → Val} {s : Cpu}
    {i : Image UInt8} (present : i ∈ intelImages)
    (image : loaded s.mem base linkedBody)
    (mapped : ResolvedImports base exports s.mem)
    (target : canonical (rebaseAddress base i.trampoline) = true)
    (disjoint : ImportDisjoint base (s.regs.rsp - 8))
    (pc : s.rip = base + BitVec.ofNat 64 i.callOffset)
    (live : s.ms = none) (away : s.rip ≠ stop) :
    let ins := importedCall i
    let beforeStub := step ins s
    let out := beforeStub.setRip (exports i.symbol)
    Segment base stop s [observe s ins] beforeStub ∧
      ImportedExec base i beforeStub
        [observe beforeStub (ripJump (i.pointerSlot - (i.trampoline + 6)))] out ∧
      out.rip = exports i.symbol ∧ out.ms = none ∧
      (if i.callOffset = 937 then
        out.regs.rsp = s.regs.rsp ∧ out.mem = s.mem
      else out.regs.rsp = s.regs.rsp - 8 ∧
        out.mem = s.mem.writeSize .q (s.regs.rsp - 8) (importLink base i) ∧
        out.mem.readSize .q out.regs.rsp = importLink base i) := by
  obtain ⟨encoded, offset⟩ := import_instruction i present
  have here : s.rip = pcAt base (importSlot i present) := by rwa [pcAt, offset]
  have before := actual_step live away image (importSlot i present) here
  rw [encoded] at before
  dsimp only
  refine ⟨before, ?_⟩
  rw [import_execution base i s live pc target]
  split
  · rename_i closing
    exact ⟨resolved_transfer (s := s.setRip (rebaseAddress base i.trampoline))
      mapped present live rfl, rfl, live, rfl, rfl⟩
  · let called := (s.push .q (importLink base i)).setRip (rebaseAddress base i.trampoline)
    have args : called.regs.rsp = s.regs.rsp - 8 := rfl
    have writes : called.mem = s.mem.writeSize .q (s.regs.rsp - 8) (importLink base i) := rfl
    have stable : ResolvedImports base exports called.mem := by
      rw [writes]
      apply imports_preserved mapped
      · intro item member n inCode
        exact writeN_outside _ _ _ _ _ (disjoint.1 item member n inCode)
      · intro item member n inSlot
        exact writeN_outside _ _ _ _ _ (disjoint.2 item member n inSlot)
    have link : called.mem.readSize .q called.regs.rsp = importLink base i :=
      read_write_word s.mem (s.regs.rsp - 8) (importLink base i)
    exact ⟨resolved_transfer (s := called) stable present live rfl, rfl, live, args, writes, link⟩

theorem native_service_identity {i : Image UInt8} (present : i ∈ intelImages) :
    ∃ service, serviceAt i.callOffset = some service ∧ service.symbol = i.symbol := by
  have mapped := List.all_eq_true.mp services_exact i present
  have symbol := beq_iff_eq.mp mapped
  cases h : serviceAt i.callOffset with
  | none => simp [h] at symbol
  | some svc => exact ⟨svc, rfl, by simpa [h] using symbol⟩

theorem invocation_resume {base stop : Val} {exports : String → Val} {s : Cpu}
    {i : Image UInt8} (present : i ∈ intelImages)
    (image : loaded s.mem base linkedBody)
    (mapped : ResolvedImports base exports s.mem)
    (target : canonical (rebaseAddress base i.trampoline) = true)
    (disjoint : ImportDisjoint base (s.regs.rsp - 8))
    (pc : s.rip = base + BitVec.ofNat 64 i.callOffset)
    (live : s.ms = none) (away : s.rip ≠ stop)
    (volatile : NativeVolatile) (value : Val) (memory : Mem) :
    let ins := importedCall i
    let beforeStub := step ins s
    let atAPI := beforeStub.setRip (exports i.symbol)
    let resumed := nativeReturn atAPI volatile value memory
    ∃ service, serviceAt i.callOffset = some service ∧ service.symbol = i.symbol ∧
      Segment base stop s [observe s ins] beforeStub ∧
      ImportedExec base i beforeStub
        [observe beforeStub (ripJump (i.pointerSlot - (i.trampoline + 6)))] atAPI ∧
      atAPI.rip = exports service.symbol ∧ resumed.regs.rax = value ∧ resumed.mem = memory ∧
      (if i.callOffset = 937 then
        resumed.rip = s.mem.readSize .q s.regs.rsp ∧ resumed.regs.rsp = s.regs.rsp + 8
      else resumed.rip = importLink base i ∧ resumed.regs.rsp = s.regs.rsp) := by
  obtain ⟨caller, imported, atAPI, _, transfer⟩ :=
    invocation_transfer present image mapped target disjoint pc live away
  obtain ⟨svc, named, symbol⟩ := native_service_identity present
  have resolved : _ = exports svc.symbol := atAPI.trans (congrArg exports symbol).symm
  refine ⟨svc, named, symbol, caller, imported, resolved, rfl, rfl, ?_⟩
  dsimp only
  by_cases closing : i.callOffset = 937
  · simp only [closing, if_true] at transfer ⊢
    obtain ⟨stack, beforeMem⟩ := transfer
    change (step (importedCall i) s).regs.rsp = _ at stack
    change (step (importedCall i) s).mem = _ at beforeMem
    constructor
    · change (step (importedCall i) s).mem.readSize .q (step (importedCall i) s).regs.rsp = _
      rw [beforeMem, stack]
    · change (step (importedCall i) s).regs.rsp + 8 = _
      rw [stack]
  · simp only [closing, if_false] at transfer ⊢
    obtain ⟨stack, _, link⟩ := transfer
    change (step (importedCall i) s).regs.rsp = _ at stack
    refine ⟨link, ?_⟩
    change (step (importedCall i) s).regs.rsp + 8 = _
    rw [stack]
    exact BitVec.sub_add_cancel _ _

end Discv5.ShellReceive.MacOS.X86_64
