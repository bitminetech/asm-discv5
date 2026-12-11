import ImportedProofs.Discv5HashARM64.Memory

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Copy.ARM64 (Within)

def count (s : State) : Nat := (s.readReg64 .x1).toNat
def sourceRegion (s : State) : Region := ⟨s.readReg64 .x0, count s⟩
def payloadRegion (s : State) : Region := ⟨stackPayloadAddress s, count s⟩

theorem payload_valid {s : State} (entry : StackEntry s) (len : count s ≤ capacity) :
    (payloadRegion s).Valid ∧ ∀ a, (payloadRegion s).Contains a → (stackOwned s).Contains a := by
  have ⟨outer, owned⟩ := stack_spot entry 432 328 (by decide) (by decide)
  change (stackInputAddress s).toNat + 328 ≤ 2^64 at outer
  have address : (stackPayloadAddress s).toNat = (stackInputAddress s).toNat + 24 := by
    change (stackInputAddress s + 24#64).toNat = _
    rw [BitVec.toNat_add, show (24#64 : Address).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  change (stackPayloadAddress s).toNat + count s ≤ 2^64 ∧ _
  change count s ≤ 304 at len
  refine ⟨by omega, ?_⟩
  intro a inside
  apply owned
  change (stackPayloadAddress s).toNat ≤ a.toNat ∧
    a.toNat < (stackPayloadAddress s).toNat + count s at inside
  change (stackInputAddress s).toNat ≤ a.toNat ∧ a.toNat < (stackInputAddress s).toNat + 328
  omega

theorem region_of_within (span : Region) (valid : span.Valid) {a : Address}
    (inside : Within span.base span.bytes a) : span.Contains a := by
  obtain ⟨i, hi, rfl⟩ := inside
  exact caller_region_contains_offset span valid i hi

theorem copyArgs_read (s : State) :
    (copyArguments s).readReg64 .x0 = stackPayloadAddress s ∧
    (copyArguments s).readReg64 .x1 = s.readReg64 .x0 ∧
    (copyArguments s).readReg64 .x2 = s.readReg64 .x1 ∧
    (copyArguments s).readReg64 .x19 = s.readReg64 .x2 ∧
    (copyArguments s).readReg64 .x20 = s.readReg64 .x3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩


def copyCode (target : Address) : Region := ⟨target, 48⟩

structure RawCopyEntry (base copy : Address) (calls : CallWords) (s : State) : Prop where
  stack : StackEntry s
  atBase : s.pc = base
  running : s.status = .Running
  limit : count s ≤ capacity
  sourceValid : (sourceRegion s).Valid
  sourceReadable : s.mem.canRead (s.readReg64 .x0) (count s) = true
  sourceSeparate : (sourceRegion s).Disjoint (stackOwned s)
  copyValid : (copyCode copy).Valid
  copySeparate : (copyCode copy).Disjoint (stackOwned s)
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  wrapperLoaded : (program base calls).CodeLoaded s.mem
  copyReloc : decode calls.copy = some (.bl (copy - (base + 72#64)))
  resumeAligned : (base + 76#64).toNat % 4 = 0
  resumeSeparate : ¬ Within copy 48 (base + 76#64)

def copyState (s : State) (target : Address) : State := callState (copyArguments s) target

private theorem copyReturn_pc (s : State) (target : Address) :
    (copyState s target).readReg64 .lr = s.pc + 76#64 := by
  change (s.pc + 72#64) + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

theorem copy_entry {base target : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s) :
    Discv5.Copy.ARM64.Entry (copyState s target) := by
  let child := copyState s target
  have regs := copyArgs_read s
  have inputReg : child.readReg64 .x1 = s.readReg64 .x0 := regs.2.1
  have countReg : Discv5.Copy.ARM64.size child = count s := by
    exact congrArg BitVec.toNat regs.2.2.1
  have destReg : child.readReg64 .x0 = stackPayloadAddress s := regs.1
  have mem : child.mem = (copyArguments s).mem := rfl
  have ⟨payload, payloadStack⟩ := payload_valid entry.stack entry.limit
  have outAddress (a : Address) (inside : Within (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) a) :
      (stackOwned s).Contains a := by
    rw [destReg, countReg] at inside
    exact payloadStack a (region_of_within (payloadRegion s) payload inside)
  have copyGrant : Discv5.Copy.ARM64.ImageLoaded target child.mem := by
    intro i
    obtain ⟨alignment, executable, original⟩ := entry.copyLoaded i
    let p := target + BitVec.ofNat 64 (4 * i.val)
    have cells : CellsOnRange child.mem s.mem p 4 := by
      intro j fit
      rw [mem]
      apply prefix_exterior entry.stack
      intro inside
      apply entry.copySeparate _
      refine ⟨?_, inside⟩
      have near := caller_region_contains_offset (copyCode target) entry.copyValid (4 * i.val + j)
        (by change 4*i.val + j < 48; have := i.isLt; omega)
      simpa only [p, copyCode, BitVec.ofNat_add, BitVec.add_assoc] using near
    refine ⟨alignment, (canExec_cells_eq _ _ _ _ cells).trans executable, ?_⟩
    have word := congrArg (fun data : BitVec 64 => data.setWidth 32)
      (readSized_cells_eq _ _ p .W32 false cells)
    have same : child.mem.read32 p = s.mem.read32 p := by
      simpa [Memory.readSized, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using word
    exact same.trans original
  have stack := entry.stack.aligned
  have modulo : s.sp.toNat % 16 = 0 := by
    have masked : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp stack
    have bits := congrArg BitVec.toNat masked
    rw [BitVec.toNat_and] at bits
    change s.sp.toNat &&& 15 = 0 at bits
    rwa [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at bits
  have childStack : child.sp.toNat % 16 = 0 := by
    change (s.sp - 432#64).toNat % 16 = 0
    rw [BitVec.toNat_sub, show (432#64 : Address).toNat = 432 from rfl,
      Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    have modRoot : (2^64 - 432 + s.sp.toNat) % 16 = 0 := by
      rw [Nat.add_mod, modulo]
      decide
    exact modRoot
  have resume : child.readReg64 .lr = base + 76#64 := by rw [copyReturn_pc, entry.atBase]
  have wrapperAtCopy := (copy_arguments_step entry.stack entry.atBase entry.wrapperLoaded entry.running).2
  have returnInsn : (program base calls).fetch (base + 76#64) = some (.addSubImm .W64 .ADD .x0 .sp 0 false) := by
    exact (wrapper_fetch base calls ⟨19, by decide⟩).trans
      (show decode 0x910003e0 = _ from by decide +kernel)
  have returnFetch := loaded_fetch_of_fetch wrapperAtCopy returnInsn
  have returnExec := fetchMem_some_canExec _ _ _ _ returnFetch
  have ownPayload : child.mem.canWrite (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) = true := by
    rw [mem, destReg, countReg]
    apply copyArguments_writable
    apply stack_write entry.stack 432 328 24 (count s) (by decide) (by decide)
    have len := entry.limit
    change count s ≤ 304 at len
    omega
  refine ⟨⟨⟨copyGrant, entry.running, ?_⟩, rfl, ownPayload, ?_, ?_, ?_⟩,
    entry.copyValid, ?_, ?_, childStack, ?_, ?_⟩
  · intro inside
    -- The continuation byte is executable within the wrapper and distinct from the copy image.
    change Within target 48 (child.readReg64 .lr) at inside
    rw [resume] at inside
    exact entry.resumeSeparate inside
  · rw [mem, inputReg, countReg]
    exact copyArguments_readable entry.sourceReadable
  · intro a code out
    exact entry.copySeparate a ⟨region_of_within (copyCode target) entry.copyValid code, outAddress a out⟩
  · intro a source out
    apply entry.sourceSeparate a
    refine ⟨?_, outAddress a out⟩
    · apply region_of_within (sourceRegion s) entry.sourceValid
      rw [inputReg, countReg] at source
      exact source
  · unfold Discv5.Copy.ARM64.source
    rw [inputReg, countReg]
    exact entry.sourceValid
  · unfold Discv5.Copy.ARM64.destination
    rw [destReg, countReg]
    exact payload
  · unfold Discv5.Copy.ARM64.continuation
    rw [resume]
    exact entry.resumeAligned
  · unfold Discv5.Copy.ARM64.continuation
    rw [resume, mem]
    exact returnExec


theorem copy_branch {base target : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s) :
    Step (program base calls) (copyArguments s) (copyState s target) := by
  have branchPC : (copyArguments s).pc = base + 72#64 := by
    change s.pc + 72#64 = base + 72#64
    rw [entry.atBase]
  have load := (copy_arguments_step entry.stack entry.atBase entry.wrapperLoaded entry.running).2
  refine wrapper_call base calls ⟨18, by decide⟩ (copyArguments s) target branchPC load entry.running ?_
  change decode calls.copy = _
  rw [branchPC]
  exact entry.copyReloc

theorem copy_steps {base target link : Address} {calls : CallWords} {s out : State}
    (run : StepsUntil (Discv5.Copy.ARM64.program target)
      (fun current => current.pc = link) s out) :
    Steps (program base calls) s out := by
  induction run with
  | refl s => exact .refl s
  | step _ head _ tail =>
    apply Steps.step _ tail
    have other (p : Address) : (Discv5.Copy.ARM64.program target).externAt? p = none := rfl
    have own (p : Address) : (program base calls).externAt? p = none := wrapper_no_hooks base p calls
    cases head with
    | exec running fetched =>
      apply Step.exec running
      simpa only [Program.fetchMem, own, other] using fetched
    | halt_unmapped running missing _ =>
      refine Step.halt_unmapped running ?_ (own _)
      simpa only [Program.fetchMem, own, other] using missing
    | extern _ hooked => simp only [other] at hooked; contradiction
    | extern_fault _ hooked => simp only [other] at hooked; contradiction

theorem steps_join {p : Program} {s t u : State} (left : Steps p s t) (right : Steps p t u) :
    Steps p s u := by
  induction left with
  | refl _ => exact right
  | step head _ ih => exact .step head (ih right)

theorem copy_stage {base target : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s) :
    ∃ out events, Steps (program base calls) s out ∧
      Discv5.Copy.ARM64.Completed (copyState s target) out events ∧
      out.pc = base + 76#64 ∧
      events.length ≤ 5 * count s + 4 ∧
      Discv5.Copy.ARM64.kept out = Discv5.Copy.ARM64.kept (copyState s target) ∧
      (∀ event ∈ events, Discv5.Copy.ARM64.Granted (copyState s target) event) ∧
      (∀ i < count s, out.mem.read8 (stackPayloadAddress s + BitVec.ofNat 64 i) =
        s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i)) ∧
      (∀ a, ¬(stackOwned s).Contains a → out.mem.cells a = s.mem.cells a) := by
  obtain ⟨out, events, done, actual, bounded, kept, safe, copied, exterior⟩ := copy_child (copy_entry entry)
  have front := (copy_arguments_step entry.stack entry.atBase entry.wrapperLoaded entry.running).1
  have ⟨payloadValid, owned⟩ := payload_valid entry.stack entry.limit
  have resume : out.pc = base + 76#64 := done.2.1.trans
    ((copyReturn_pc s target).trans (congrArg (· + 76#64) entry.atBase))
  refine ⟨out, events, steps_join front (.step (copy_branch entry) (copy_steps actual)),
    done, resume, bounded, kept, safe, ?_, ?_⟩
  · intro i within
    have inSource := caller_region_contains_offset (sourceRegion s) entry.sourceValid i within
    have unaltered := prefix_exterior entry.stack (entry.sourceSeparate _ ⟨inSource, ·⟩)
    exact (copied i within).trans (read8_of_cell _ unaltered)
  · intro a outside
    have apart : ¬ Within (stackPayloadAddress s) (count s) a := by
      intro inside
      exact outside (owned a (region_of_within (payloadRegion s) payloadValid inside))
    exact (exterior a apart).trans (prefix_exterior entry.stack outside)

end Discv5.Hash.ARM64
