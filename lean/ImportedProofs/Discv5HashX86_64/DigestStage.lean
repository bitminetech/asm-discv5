import ImportedProofs.Discv5HashX86_64.WrapperEntry

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Environment Event ReportedAccess platformState callEvents)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.Keccak256.X86_64 (callMemory logicalAuthority observations callCode roundBody)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def reference (selector : Val) (message : Crypto.Reference.ByteList) :=
  if selector = 0#64 then Crypto.Reference.sha256 message else Crypto.Reference.keccak256 message

def writesBeforeInput (s : Cpu) : Region := ⟨(writableStack s).base, 512⟩

inductive DigestExecution (base sha keccak : Val) (prepared : Cpu) (message : Crypto.Reference.ByteList)
    {borrow : BorrowScope} (env : Environment borrow) (tick : Nat) (start : Mem)
    (out : Cpu) (events : List Event) : Prop where
  | sha (selected : selector prepared = 0#64) :
      Crypto.X86_64.ScheduledExecution sha env tick {shaEntry base sha prepared with mem := start} events out →
      DigestExecution base sha keccak prepared message env tick start out events
  | keccak (selected : selector prepared ≠ 0#64) :
      Crypto.Keccak256.X86_64.ScheduledExecution keccak
        (logicalAuthority keccak (callMemory keccak (keccakEntry base keccak prepared) 328) message) env tick
        {keccakEntry base keccak prepared with mem := start} events out →
      DigestExecution base sha keccak prepared message env tick start out events

inductive PublicDigestTrace (base sha keccak : Val) (prepared : Cpu)
    (message : Crypto.Reference.ByteList) : List Event → Prop where
  | sha (choice : selector prepared = 0#64) :
      PublicDigestTrace base sha keccak prepared message (callEvents sha (shaEntry base sha prepared) message)
  | keccak (choice : selector prepared ≠ 0#64)
      (entry : RawKeccakEntry keccak (keccakEntry base keccak prepared) message 328) :
      PublicDigestTrace base sha keccak prepared message
        (observations (callCode roundBody message.bytes) (keccakEntry base keccak prepared))

structure DigestStage (base sha keccak : Val) (s prepared out : Cpu) (n : Nat)
    (env : Environment (scope s n base sha keccak)) (tick : Nat) (start : Mem)
    (inst : Instr) (events : List Event) : Prop where
  fetch : Discv5.Hash.X86_64.fetch base prepared = some inst
  call : X86.step inst prepared = childState base prepared sha keccak
  execution : DigestExecution base sha keccak prepared (messageAt s n) env tick start out events
  resume : out.rip = base + BitVec.ofNat 64 (resumeOffset prepared)
  stack : out.regs.get .rsp = localBase s
  live : out.ms = none
  platform : platformState out = platformState prepared
  trace : PublicDigestTrace base sha keccak prepared (messageAt s n) events
  status : out.regs.get .rax = BitVec.ofNat 64 (reference (s.regs.get .rcx) (messageAt s n)).1
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rdx) =
    (reference (s.regs.get .rcx) (messageAt s n)).2.map UInt8.toBitVec
  access : ∀ e ∈ events, CallAccess (scope s n base sha keccak) (ReportedAccess e.1 e.2.1 e.2.2)
  keeps : ∀ p, (scope s n base sha keccak).protected p → ¬(writesBeforeInput s).Contains p →
    ¬(digestOutput s).Contains p → out.mem.read p = (copiedMemory s n).read p

theorem child_frame_end {s : Cpu} {depth : Nat} (limit : depth ≤ 504)
    (below : 904 ≤ (s.regs.get .rsp).toNat) :
    let region : Region := ⟨localBase s - 8#64 - BitVec.ofNat 64 depth, depth + 8⟩
    ∀ p : Val, region.Contains p → (writesBeforeInput s).Contains p := by
  let region : Region := ⟨localBase s - 8#64 - BitVec.ofNat 64 depth, depth + 8⟩
  have childSP := child_stack_nat s below
  have frameSP : region.base.toNat = (localBase s - 8#64).toNat - depth := by
    change (localBase s - 8#64 - BitVec.ofNat 64 depth).toNat = _
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (BitVec.ofNat 64 depth).toNat ≤ (localBase s - 8#64).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  change ∀ p : Val, region.Contains p → (writesBeforeInput s).Contains p
  intro p inside
  change region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + (depth+8) at inside
  change (writableStack s).base.toNat ≤ p.toNat ∧ p.toNat < (writableStack s).base.toNat + 512
  rw [stack_nat s below]
  rw [frameSP] at inside
  omega

private theorem call_push_preserves {s : Cpu} (below : 904 ≤ (s.regs.get .rsp).toNat)
    (m : Mem) (ret p : Val) (outside : ¬(writesBeforeInput s).Contains p) :
    (m.writeSize .q (localBase s - 8#64) ret).read p = m.read p := by
  have ⟨valid, _, _⟩ := childFrame s below (by decide : 0 ≤ 504)
  have endSpan := child_frame_end (by decide : 0 ≤ 504) below p
  simp only [BitVec.sub_zero, Nat.zero_add] at valid endSpan
  exact push_before_byte_list _ _ _ _ (Crypto.ARM64.Imported.caller_outside_delta _ valid p (fun h => outside (endSpan h)))

theorem checked_digest_stage {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s prepared : Cpu} {n : Nat} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (ready : Prepared base shaWord keccakWord s prepared n)
    (env : Environment (scope s n base sha keccak)) (tick : Nat) (start : Mem)
    (same : KeepsBorrowed (scope s n base sha keccak) (childState base prepared sha keccak).mem.read start.read) :
    ∃ inst out events, DigestStage base sha keccak s prepared out n env tick start inst events := by
  by_cases selected : selector prepared = 0#64
  · let child := shaEntry base sha prepared
    have shape := sha_child_state base sha keccak prepared selected
    have regs : ChildRegisters s child := sha_registers base sha ready.stack ready.input ready.output
    have placement := sha_placement (message := messageAt s n) entry.regions regs entry.readable entry.writable entry.executeSHA
    have ⟨reads, writes⟩ := sha_geometry entry.regions regs
    have childMem : child.mem = (copiedMemory s n).writeSize .q (localBase s - 8#64) (base + 74#64) := by
      simp only [child, shaEntry, ready.stack, ready.memory]
    have childImage : Crypto.X86_64.ImageLoaded sha child.mem := by
      rw [childMem]
      exact pushed_sha_image entry.regions entry.live entry.countBound _ entry.shaImage
    have childLink : child.mem.readSize .q (child.regs.get .rsp) = base + 74#64 := by
      rw [childMem, regs.stack, Crypto.X86_64.read64_write64]
    have pc : prepared.rip = base + 69#64 := by
      simpa only [callOffset, if_pos selected] using ready.atCall
    rw [shape] at same
    obtain ⟨i, out, events, fetched, transitioned, run, result, access, trace⟩ :=
      actual_sha base sha keccak shaWord keccakWord s prepared n entry.countBound entry.live entry.count
        (input_outside entry.regions) ready.live pc selected ready.stack ready.input ready.memory
        (sha_pointer entry.regions) (wrapper_pointer entry.regions 74 (by decide)) entry.linked ready.code
        authority placement childImage reads writes env tick start same
    refine ⟨i, out, events, fetched, transitioned.trans shape.symm, .sha selected run, ?_, ?_, result.running, result.platform, trace.symm ▸ .sha selected, ?_, ?_, access, ?_⟩
    · rw [result.returns, childLink]
      simp [resumeOffset, callOffset, selected]
    · rw [result.stack, regs.stack, BitVec.sub_add_cancel]
    · rw [result.status]
      simp [reference, ← ready.choice, selected]
    · rw [← regs.output, result.digest]
      simp [reference, ← ready.choice, selected]
    · intro p owned outside notDigest
      have frame : ¬(Crypto.X86_64.stackRegion child).Contains p := by
        simp only [Crypto.X86_64.stackRegion, Crypto.X86_64.frameBase, regs.stack]
        exact fun h => outside (child_frame_end (Nat.le_refl 504) entry.regions.stackBelow p h)
      have noOutput : ¬(Crypto.X86_64.outputRegion child).Contains p := by
        simpa only [Crypto.X86_64.outputRegion, digestOutput, regs.output] using notDigest
      rw [result.preservesBorrowed p owned frame noOutput, childMem]
      exact call_push_preserves entry.regions.stackBelow _ _ p outside
  · let child := keccakEntry base keccak prepared
    have shape := keccak_child_state base sha keccak prepared selected
    have regs : ChildRegisters s child := keccak_registers base keccak ready.stack ready.input ready.output
    have placement := keccak_placement entry.regions regs entry.countBound
    have ⟨_, output, _, frameEq, reads, writes⟩ := keccak_geometry entry.regions regs
    have childMem : child.mem = (copiedMemory s n).writeSize .q (localBase s - 8#64) (base + 81#64) := by
      simp only [child, keccakEntry, ready.stack, ready.memory]
      rfl
    have childImage := pushed_keccak_image entry.regions entry.live entry.countBound _ childMem entry.keccakImage
    have constants := pushed_keccak_constants entry.regions entry.live entry.countBound _ childMem entry.keccakConstants
    have childLink : child.mem.readSize .q (child.regs.get .rsp) = base + 81#64 := by
      rw [childMem, regs.stack, Crypto.X86_64.read64_write64]
    have pc : prepared.rip = base + 76#64 := by
      simpa only [callOffset, if_neg selected] using ready.atCall
    rw [shape] at same
    obtain ⟨i, out, events, fetched, transitioned, run, result, access, rawEntry, trace⟩ :=
      actual_keccak_unaligned base sha keccak shaWord keccakWord s prepared n entry.countBound entry.live entry.count
        (input_outside entry.regions) ready.live ready.forward pc selected ready.stack ready.input ready.memory
        (keccak_pointer entry.regions) (wrapper_pointer entry.regions 81 (by decide)) entry.linked ready.code
        placement childImage constants reads writes env tick start same
    refine ⟨i, out, events, fetched, transitioned.trans shape.symm, .keccak selected run, ?_, ?_, result.running, result.platform, trace.symm ▸ .keccak selected rawEntry, ?_, ?_, access, ?_⟩
    · rw [result.returns, childLink]
      simp [resumeOffset, callOffset, selected]
    · rw [result.stack, regs.stack, BitVec.sub_add_cancel]
    · rw [result.status]
      simp [reference, ← ready.choice, selected]
    · rw [← regs.output, result.digest]
      simp [reference, ← ready.choice, selected]
    · intro p owned outside notDigest
      have frame : ¬(callMemory keccak child 328).frame.Contains p := by
        rw [frameEq]
        exact fun h => outside (child_frame_end (by decide : 488 ≤ 504) entry.regions.stackBelow p h)
      have noOutput : ¬(callMemory keccak child 328).digest.Contains p := by
        rwa [output]
      rw [result.preservesBorrowed p owned frame noOutput, childMem]
      exact call_push_preserves entry.regions.stackBelow _ _ p outside

end Discv5.Hash.X86_64
