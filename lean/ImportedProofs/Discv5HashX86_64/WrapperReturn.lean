import ImportedProofs.Discv5HashX86_64.DigestStage

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Environment Event savedReg read64_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset memoryBytes32)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem slot_map (s : Cpu) (i : Fin 6) :
    localBase s + 344#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      localBase s + BitVec.ofNat 64 (344 + 8 * (5 - i.val)) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem frame_gap {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) {off : Nat} (within : off < 392) :
    (writableStack s).Contains (localBase s + BitVec.ofNat 64 off) ∧
    ¬(writesBeforeInput s).Contains (localBase s + BitVec.ofNat 64 off) := by
  have inLocal := caller_region_contains_offset _ (local_valid s regions.stackBelow) off within
  have address : (localBase s + BitVec.ofNat 64 off).toNat = (localBase s).toNat + off := by
    have fit := local_valid s regions.stackBelow
    change (localBase s).toNat + 392 ≤ 2^64 at fit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨locals_inside regions.stackBelow inLocal, ?_⟩
  rintro ⟨_, upper⟩
  change (localBase s + BitVec.ofNat 64 off).toNat < (writableStack s).base.toNat + 512 at upper
  rw [address, local_nat s regions.stackBelow, stack_nat s regions.stackBelow] at upper
  have := regions.stackBelow
  omega

theorem saved_after_copy (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 304) (i : Fin 6) :
    (copiedMemory s n).readSize .q (localBase s + BitVec.ofNat 64 (344 + 8 * (5 - i.val))) =
      s.regs.get (savedReg i) := by
  let off := 344 + 8 * (5 - i.val)
  have eq : (copiedMemory s n).readSize .q (localBase s + BitVec.ofNat 64 off) =
      (setup s).mem.readSize .q (localBase s + BitVec.ofNat 64 off) := by
    apply read_word_congr
    intro j within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact payload_preserves_stack s n bound (off+j) (by dsimp [off]; have := i.isLt; omega)
      (.inr (by dsimp [off]; omega))
  rw [eq, setup_memory s live]
  unfold preparedMemory savedMemory
  dsimp only [off]
  obtain ⟨j, fit⟩ := i
  have zero (m : Mem) (v : Val) (rd : Nat) (hi : rd + 8 ≤ 392) (lo : 8 ≤ rd) :
      (m.writeSize .q (localBase s) v).readSize .q (localBase s + BitVec.ofNat 64 rd) =
        m.readSize .q (localBase s + BitVec.ofNat 64 rd) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      read_word_after_distinct_word m (localBase s) v rd 0 hi (by decide) (.inr lo)
  interval_cases j
  all_goals norm_num [savedReg]
  · rw [read_word_after_distinct_word (rd := 384) (wr := 16) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 384) (wr := 8) _ _ _ (by decide) (by decide) (by decide),
      zero _ _ 384 (by decide) (by decide),
      read_word_after_distinct_word (rd := 384) (wr := 344) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 384) (wr := 352) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 384) (wr := 360) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 384) (wr := 368) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 384) (wr := 376) _ _ _ (by decide) (by decide) (by decide),
      read64_write64]
  · rw [read_word_after_distinct_word (rd := 376) (wr := 16) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 376) (wr := 8) _ _ _ (by decide) (by decide) (by decide),
      zero _ _ 376 (by decide) (by decide),
      read_word_after_distinct_word (rd := 376) (wr := 344) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 376) (wr := 352) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 376) (wr := 360) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 376) (wr := 368) _ _ _ (by decide) (by decide) (by decide),
      read64_write64]
  · rw [read_word_after_distinct_word (rd := 368) (wr := 16) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 368) (wr := 8) _ _ _ (by decide) (by decide) (by decide),
      zero _ _ 368 (by decide) (by decide),
      read_word_after_distinct_word (rd := 368) (wr := 344) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 368) (wr := 352) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 368) (wr := 360) _ _ _ (by decide) (by decide) (by decide),
      read64_write64]
  · rw [read_word_after_distinct_word (rd := 360) (wr := 16) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 360) (wr := 8) _ _ _ (by decide) (by decide) (by decide),
      zero _ _ 360 (by decide) (by decide),
      read_word_after_distinct_word (rd := 360) (wr := 344) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 360) (wr := 352) _ _ _ (by decide) (by decide) (by decide),
      read64_write64]
  · rw [read_word_after_distinct_word (rd := 352) (wr := 16) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 352) (wr := 8) _ _ _ (by decide) (by decide) (by decide),
      zero _ _ 352 (by decide) (by decide),
      read_word_after_distinct_word (rd := 352) (wr := 344) _ _ _ (by decide) (by decide) (by decide),
      read64_write64]
  · rw [read_word_after_distinct_word (rd := 344) (wr := 16) _ _ _ (by decide) (by decide) (by decide),
      read_word_after_distinct_word (rd := 344) (wr := 8) _ _ _ (by decide) (by decide) (by decide),
      zero _ _ 344 (by decide) (by decide),
      read64_write64]

theorem link_after_digest {base sha keccak : Val} {s prepared out : Cpu} {n : Nat}
    {env : Environment (scope s n base sha keccak)} {tick : Nat} {start : Mem}
    {inst : Instr} {events : List Event}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none) (bound : n ≤ 304)
    (stage : DigestStage base sha keccak s prepared out n env tick start inst events) :
    out.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply read_word_congr
  intro i hi
  let p := s.regs.get .rsp + BitVec.ofNat 64 i
  have shared : (callerLink s).Contains p :=
    caller_region_contains_offset _ regions.stackAbove i hi
  have touch : (scope s n base sha keccak).shared p := .inr (.inl shared)
  have noDigest : ¬(digestOutput s).Contains p := fun h => regions.separate p (.inr h) touch
  have noFrame : ¬(writesBeforeInput s).Contains p := by
    intro h
    apply regions.separate p (.inl _) touch
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 512 ≤ 904) _)⟩
  exact (stage.keeps p (.inl touch) noFrame noDigest).trans
    (copied_exterior s n bound live p (external_local regions touch))

theorem saved_after_digest {base sha keccak : Val} {s prepared out : Cpu} {n : Nat}
    {env : Environment (scope s n base sha keccak)} {tick : Nat} {start : Mem}
    {inst : Instr} {events : List Event}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none) (bound : n ≤ 304)
    (stage : DigestStage base sha keccak s prepared out n env tick start inst events) (i : Fin 6) :
    out.mem.readSize .q (localBase s + BitVec.ofNat 64 (344 + 8 * (5 - i.val))) =
      s.regs.get (savedReg i) := by
  refine (read_word_congr _ _ _ ?_).trans (saved_after_copy s live n bound i)
  intro j width
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ⟨stack, notFrame⟩ := frame_gap regions (off := 344 + 8 * (5 - i.val) + j)
    (by have := i.isLt; omega)
  exact stage.keeps _ (.inr (.inl stack)) notFrame (fun h => regions.stackDigest _ ⟨stack,h⟩)

theorem code_after_digest {base sha keccak : Val} {s prepared out : Cpu} {n : Nat}
    {shaWord keccakWord : UInt32} {env : Environment (scope s n base sha keccak)}
    {tick : Nat} {start : Mem} {inst : Instr} {events : List Event}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none) (bound : n ≤ 304)
    (wrapper : imageLoaded base s.mem shaWord keccakWord)
    (stage : DigestStage base sha keccak s prepared out n env tick start inst events) :
    imageLoaded base out.mem shaWord keccakWord := by
  apply wrapper_image_transport wrapper
  intro i hi
  let p := base + BitVec.ofNat 64 i
  have shared : (wrapperBytes base).Contains p :=
    caller_region_contains_offset _ regions.codeValid i hi
  have touch : (scope s n base sha keccak).shared p := .inr (.inr (.inl shared))
  have noDigest : ¬(digestOutput s).Contains p := fun h => regions.separate p (.inr h) touch
  have noFrame : ¬(writesBeforeInput s).Contains p := by
    intro h
    apply regions.separate p (.inl _) touch
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 512 ≤ 904) _)⟩
  exact (stage.keeps p (.inl touch) noFrame noDigest).trans
    (copied_exterior s n bound live p (external_local regions touch))

structure WrapperReturn (base : Val) (begin out : Cpu) (n : Nat)
    (middle : Cpu) : Prop where
  start : middle.rip = base + 81#64
  run : DispatchTrace base middle (returnCode 344#64 7) out
  link : out.rip = begin.mem.readSize .q (begin.regs.get .rsp)
  stack : out.regs.get .rsp = begin.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = begin.regs.get (savedReg i)
  digest : memoryBytes32 (byteView out.mem) (begin.regs.get .rdx) =
    (reference (begin.regs.get .rcx) (messageAt begin n)).2.map UInt8.toBitVec

theorem checked_return_stage {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s prepared childOut : Cpu} {n : Nat} {authority : Authority}
    {env : Environment (scope s n base sha keccak)} {tick : Nat} {start : Mem}
    {inst : Instr} {events : List Event}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (stage : DigestStage base sha keccak s prepared childOut n env tick start inst events) :
    let middle := {childOut with rip := base + 81#64}
    ∃ out, WrapperReturn base s out n middle ∧
      (if selector prepared = 0#64 then
        Discv5.Hash.X86_64.fetch base childOut = some skipKeccak ∧ X86.step skipKeccak childOut = middle
      else childOut = middle) := by
  let middle := {childOut with rip := base + 81#64}
  let out := restoredState middle 344#64 7
  have code := code_after_digest entry.regions entry.live entry.countBound entry.wrapper stage
  have letter := link_after_digest entry.regions entry.live entry.countBound stage
  have stackAt : middle.regs.get .rsp + 344#64 + 48#64 = s.regs.get .rsp := by
    change childOut.regs.get .rsp + 344#64 + 48#64 = _
    rw [stage.stack, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have canonical : canonical (middle.mem.readSize .q (middle.regs.get .rsp + 344#64 + 48#64)) = true := by
    rw [stackAt]
    exact letter ▸ entry.link
  have trace := fetched_restore base middle shaWord keccakWord rfl stage.live code canonical
  obtain ⟨sp, pc, noWrite⟩ := restored_stack_and_link middle 344#64 7
  refine ⟨out, ⟨rfl, trace, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [pc, stackAt]
    exact letter
  · rw [sp]
    change childOut.regs.get .rsp + 344#64 + 56#64 = _
    rw [stage.stack, BitVec.add_assoc]
    unfold localBase
    bv_omega
  · intro i
    rw [restored_register]
    change childOut.mem.readSize .q (childOut.regs.get .rsp + 344#64 + _) = _
    rw [stage.stack, slot_map]
    exact saved_after_digest entry.regions entry.live entry.countBound stage i
  · rw [noWrite]
    exact stage.digest
  · by_cases selected : selector prepared = 0#64
    · rw [if_pos selected]
      have atResume : childOut.rip = base + 74#64 := by
        simpa only [resumeOffset, callOffset, if_pos selected] using stage.resume
      exact fetched_sha_resume base childOut shaWord keccakWord atResume stage.live code
        (wrapper_pointer entry.regions 81 (by decide))
    · rw [if_neg selected]
      have atResume : childOut.rip = base + 81#64 := by
        simpa only [resumeOffset, callOffset, if_neg selected] using stage.resume
      cases childOut
      simp only [middle, Cpu.mk.injEq, and_true, true_and] at *
      exact atResume

end Discv5.Hash.X86_64
