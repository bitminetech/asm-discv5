import ImportedProofs.Discv5SendWhoareyouX86_64.Prefix

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside EncodedByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Reseed.X86_64 (read_word_congr)

theorem Entry.scratch_byte {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (off : Nat) (fits : off < 65536) :
    (scratchRegion s).Contains (s.regs.rdi + BitVec.ofNat 64 off) :=
  caller_region_contains_offset _ entry.scratch off fits

theorem Entry.call_scratch {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (sp : before.regs.rsp = s.regs.rsp - 56#64) (target x : Val) (hit : (scratchRegion s).Contains x) :
    (called before target).mem.read x = before.mem.read x := by
  apply call_write_footprint entry.stack sp
  intro found
  exact entry.stackScratch _ ⟨regionSlice_inside _ _ _ (private_stack_valid entry.stack)
    (by change 1432 ≤ 1488; decide) _ found, hit⟩

theorem mask_header_congr {s : Cpu} {a b : Mem} {challenge : Challenge}
    (encoded : EncodedByteList (byteView a) (inputBuffer s).base (headerList challenge))
    (cells : ∀ i < 72, b.read ((inputBuffer s).base + BitVec.ofNat 64 i) =
       a.read ((inputBuffer s).base + BitVec.ofNat 64 i)) :
    EncodedByteList (byteView b) (inputBuffer s).base (headerList challenge) := by
  have word (off : Nat) (fits : off + 8 ≤ 72) :
      b.readSize .q ((inputBuffer s).base + BitVec.ofNat 64 off) =
        a.readSize .q ((inputBuffer s).base + BitVec.ofNat 64 off) := by
    apply read_word_congr
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (by omega)
  have cap := word 0 (by decide)
  simp only [BitVec.add_zero] at cap
  obtain ⟨capacity, offset, count, bytes⟩ := encoded
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← byteView_read64, cap, byteView_read64]
    exact capacity
  · rw [← byteView_read64, word 8 (by decide), byteView_read64]
    exact offset
  · rw [← byteView_read64, word 16 (by decide), byteView_read64]
    exact count
  · intro i
    have within : i.val < 47 := by simpa only [header_count] using i.isLt
    have data := bytes i
    change a.read ((inputBuffer s).base + BitVec.ofNat 64 (24 + i.val)) = _ at data
    change b.read ((inputBuffer s).base + BitVec.ofNat 64 (24 + i.val)) = _
    rw [cells _ (show 24 + i.val < 72 by omega)]
    exact data

theorem Entry.mask_input_congr {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} {old new : Mem} (entry : Entry p a actual s challenge)
    (encoded : EncodedByteList (byteView old) (inputBuffer s).base (headerList challenge))
    (capacity : old.readSize .q (maskBuffer s).base = 72#64)
    (frame : ∀ x, (scratchRegion s).Contains x → new.read x = old.read x) :
    EncodedByteList (byteView new) (inputBuffer s).base (headerList challenge) ∧
      new.readSize .q (maskBuffer s).base = 72#64 := by
  constructor
  · apply mask_header_congr encoded
    intro i inside
    apply frame
    change (scratchRegion s).Contains (s.regs.rdi + 11016#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 11016 = 11016#64 from rfl, ← BitVec.ofNat_add]
    exact entry.scratch_byte _ (by omega)
  · rw [← capacity]
    apply read_word_congr
    intro i inside
    apply frame
    change (scratchRegion s).Contains (s.regs.rdi + 11096#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 11096 = 11096#64 from rfl, ← BitVec.ofNat_add]
    exact entry.scratch_byte _ (by omega)

set_option maxHeartbeats 4000000 in
theorem Entry.mask_follow {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    {env : Environment (p.scope s actual)} {start : Nat}
    (headerRun : HeaderPrefix p s (p.scope s actual) env start challenge) (tick : Nat)
    (m : Mem) (held : KeepsBorrowed (p.scope s actual) headerRun.copied.result.mem.read m.read) :
    let current := headerRun.copied.result
    let observations := scalarEvents Fragment.mask.instructions current
    let before := Fragment.mask.run current
    ∃ (beforeMem afterMem : Mem) (child : WrapperInvocation p.ctr),
      Scheduled p.base p.words env tick {current with mem := m} observations {before with mem := beforeMem} ∧
      Scheduled p.base p.words env (tick + observations.length) {before with mem := beforeMem}
        [CallEvent .ctr p.base p.copy p.ctr p.send before] {called before p.ctr with mem := afterMem} ∧
      child.cpu = {called before p.ctr with mem := afterMem} ∧
      child.scope = wrapperScope p.ctr child.cpu 72 72 ∧
      MaskLayout s child.cpu ∧ MaskInput child challenge ∧ Images p child.cpu ∧
      child.cpu.mem.readSize .q child.cpu.regs.rsp = Callee.ctr.resume p.base ∧
      (∀ x, (p.scope s actual).shared x → child.cpu.mem.read x = s.mem.read x) ∧
      (∀ x, (p.scope s actual).protected x → ¬(regionSlice (privateStack s) 1424 8).Contains x →
        child.cpu.mem.read x = current.mem.read x) := by
  dsimp only
  let current := headerRun.copied.result
  let before := Fragment.mask.run current
  let timer := tick + (scalarEvents Fragment.mask.instructions current).length
  have maskPC : current.rip = p.base + BitVec.ofNat 64 Fragment.mask.sites.head! := headerRun.copied.resume
  obtain ⟨_, _, _, scheduled⟩ := fragment_schedule (Location.mask (original := s))
    maskPC headerRun.copied.live entry.stack entry.scratch entry.ownCode entry.relocations
    headerRun.copied.resident.caller entry.codeImmutable env tick
  obtain ⟨beforeMem, maskPath, maskHeld⟩ := scheduled m held
  obtain ⟨live, beforePC, beforeMemory, _, _, _, _, _⟩ := mask_arguments current headerRun.copied.live
  have beforeMemEq : before.mem = current.mem := beforeMemory
  have beforeImages : Images p before := entry.images_of_frame headerRun.copied.resident
    (fun x _ => congrArg (fun (ram : Mem) => ram.read x) beforeMemEq)
  have callPC : before.rip = p.base + BitVec.ofNat 64 Callee.ctr.site := by
    change (Fragment.mask.run current).rip = _
    rw [beforePC, maskPC, BitVec.add_assoc]
    rfl
  have beforeReady := entry.call_ready beforeImages .ctr live callPC
  have saved := headerRun.saved.fragment .mask headerRun.copied.live (.inl rfl)
  have layout := mask_call headerRun.saved headerRun.copied.live p.ctr
  obtain ⟨afterMem, callPath, callHeld⟩ := call_schedule beforeReady saved.sp entry.stack entry.ownCode
    env timer beforeMem maskHeld
  have heldActual : KeepsBorrowed (p.scope s actual) (called before p.ctr).mem.read afterMem.read :=
    callHeld
  have scratch (x : Val) (hit : (scratchRegion s).Contains x) :
      afterMem.read x = current.mem.read x := by
    calc
      afterMem.read x = (called before p.ctr).mem.read x := heldActual x (.inr (.inr (.inl hit)))
      _ = before.mem.read x := entry.call_scratch saved.sp p.ctr x hit
      _ = current.mem.read x := congrArg (fun (ram : Mem) => ram.read x) beforeMemEq
  obtain ⟨encoded, capacity⟩ := entry.mask_input_congr headerRun.encoded headerRun.capacity scratch
  have images : Images p {called before p.ctr with mem := afterMem} :=
    entry.images_of_frame (entry.called_images beforeImages saved.sp p.ctr)
      (fun x hit => heldActual x (.inl hit))
  have shared (x : Val) (hit : (p.scope s actual).shared x) : afterMem.read x = s.mem.read x := by
    have savedSlot : ¬(regionSlice (privateStack s) 1424 8).Contains x := fun inStack =>
      entry.noAlias x hit (.inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
        (by change 1432 ≤ 1488; decide) x inStack))
    calc
      afterMem.read x = (called before p.ctr).mem.read x := heldActual x (.inl hit)
      _ = before.mem.read x := call_write_footprint entry.stack saved.sp _ x savedSlot
      _ = current.mem.read x := congrArg (fun (ram : Mem) => ram.read x) beforeMemEq
      _ = s.mem.read x := headerRun.shared x hit
  have back : afterMem.readSize .q (before.regs.rsp - 8#64) = Callee.ctr.resume p.base := by
    have original : (called before p.ctr).mem.readSize .q (before.regs.rsp - 8#64) =
        Callee.ctr.resume p.base := beforeReady.continuation
    rw [← original]
    apply read_word_congr
    intro i inside
    apply heldActual
    apply Or.inr
    apply Or.inl
    have point := caller_region_contains_offset (privateStack s) (private_stack_valid entry.stack)
      (1424 + i) (by change 1424 + i < 1488; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
    have addr : (privateStack s).base + 1424#64 = before.regs.rsp - 8#64 := by
      rw [show before.regs.rsp = s.regs.rsp - 56#64 from saved.sp]
      simp [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [addr] at point
    exact point
  have outputCapacity : wrapperOutputCapacity {called before p.ctr with mem := afterMem} = 72#64 := by
    unfold wrapperOutputCapacity
    rw [show ({called before p.ctr with mem := afterMem} : Cpu).regs.get .rcx = (maskBuffer s).base from layout.output]
    exact capacity
  have actualLayout : MaskLayout s {called before p.ctr with mem := afterMem} :=
    ⟨layout.stack, layout.key, layout.counter, layout.input, layout.output⟩
  obtain ⟨child, childCPU, scope, input⟩ := entry.mask_ready (before := before) (m := afterMem) live actualLayout images encoded
    (fun x hit => shared x (.inr (.inr (.inr (.inr (.inr (.inl hit))))))) outputCapacity back
  refine ⟨beforeMem, afterMem, child, maskPath, callPath, childCPU, ?_, ?_, input, ?_, ?_, ?_, ?_⟩
  · rw [childCPU]
    exact scope
  · rw [childCPU]
    exact actualLayout
  · rw [childCPU]
    exact images
  · rw [childCPU]
    exact back
  · rw [childCPU]
    exact shared
  · rw [childCPU]
    intro x hit outside
    calc
      afterMem.read x = (called before p.ctr).mem.read x := heldActual x hit
      _ = before.mem.read x := call_write_footprint entry.stack saved.sp _ x outside
      _ = current.mem.read x := congrArg (fun (ram : Mem) => ram.read x) beforeMemEq

theorem Entry.mask_execute {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (env : Environment (p.scope s actual)) (tick : Nat) (child : WrapperInvocation p.ctr)
    (scope : child.scope = wrapperScope p.ctr child.cpu 72 72)
    (layout : MaskLayout s child.cpu) (input : MaskInput child challenge)
    (images : Images p child.cpu) :
    ∃ out trace,
      (∃ localEnv : child.Environment,
        (∀ i state, localEnv.memory i state = env.memory (tick + i) state) ∧
        (∀ i state, localEnv.event i state = env.event (tick + i) state) ∧
        CtrScheduledRun p.ctr child.authority localEnv 0 child.cpu trace out) ∧
      trace.length ≤ child.bound ∧ WrapperResult child out ∧ Images p out ∧
      EncodedByteList (byteView out.mem) (maskBuffer s).base (maskedList challenge) ∧
      PlatformEffects child.cpu out ∧
      (∀ x, (p.scope s actual).protected x → ¬child.scope.exclusive x → out.mem.read x = child.cpu.mem.read x) ∧
      ∀ e ∈ trace, CallAccess child.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨parentReads, parentWrites⟩ := borrow_mask (base := p.base) (copy := p.copy) (send := p.send)
    (ctr := p.ctr) (capacity := actual) layout entry.stack entry.scratch entry.challenge.valid
  have reads (x) (hit : child.scope.protected x) : (p.scope s actual).protected x := by
    rw [scope] at hit
    exact parentReads x hit
  have writes (x) (hit : child.scope.exclusive x) : (p.scope s actual).exclusive x := by
    rw [scope] at hit
    exact parentWrites x hit
  let localEnv : child.Environment := {
    memory := fun i s => env.memory (tick + i) s
    event := fun i s => env.event (tick + i) s
    keeps := fun i s x h => env.keeps (tick + i) s x (reads x h)
    permitted := fun i s =>
      let covered := env.permitted (tick + i) s
      ⟨fun x h => covered.1 x (writes x h), fun x h => covered.2.1 x (reads x h),
       fun x h => covered.2.2.1 x (reads x h), fun x h => covered.2.2.2 x (reads x h)⟩ }
  have complete : Crypto.HMACSHA256.BorrowedNative.Complete wrapperSpecification :=
    aes128_ctr.equal.referenceAndSafety
  obtain ⟨out, trace, run, bound, result, access⟩ := complete child localEnv
  have granted e (there : e ∈ trace) : CallAccess child.scope (ReportedAccess e.1 e.2.1 e.2.2) :=
    access e there _ (List.mem_singleton_self _)
  have unchanged := mask_preserves_borrow run granted
    (heldBytes := (p.scope s actual).protected) (fun i state x hit => env.keeps (tick + i) state x hit)
  have retained := entry.images_of_frame images
    (fun x hit => unchanged x (.inl hit) (fun writesThere => entry.noAlias x hit (writes x writesThere)))
  have encoded := (input.output result).2
  rw [layout.output] at encoded
  exact ⟨out, trace, ⟨localEnv, fun _ _ => rfl, fun _ _ => rfl, run⟩, bound, result,
    retained, encoded, mask_platform_effects run, unchanged, granted⟩

end Discv5.SendWhoareyou.X86_64
