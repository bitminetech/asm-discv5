import ImportedProofs.Discv5HKDFExtract.UserDecode.Replay
import Proofs.HKDFSHA256.RISCV64ExtractSymbolicEqual

namespace Discv5.Imported.HKDFExtract.RISCV64.User
open Crypto.RISCV64 Crypto.Reference Crypto.HMACSHA256.RISCV64 Crypto.HKDFSHA256.RISCV64
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private def Good (base : Addr) (xs : List (List Access)) := ∀ e ∈ xs, ExtractOnly base e

@[local simp] private theorem good_nil (base : Addr) : Good base [] := by simp [Good]
@[local simp] private theorem good_cons {base : Addr} {x : List Access} {xs : List (List Access)} :
    Good base (x :: xs) ↔ ExtractOnly base x ∧ Good base xs := by
  simp only [Good, List.forall_mem_cons]
@[local simp] private theorem good_append {base : Addr} {xs ys : List (List Access)} :
    Good base (xs ++ ys) ↔ Good base xs ∧ Good base ys := by
  simp only [Good, List.forall_mem_append]
@[local simp] private theorem fetch_only {base pc : Addr} {width : Nat} {xs : List Access} :
    ExtractOnly base (.fetch pc width :: xs) ↔
      expand.image.size ≤ (pc - routineAddress base expand).toNat ∧ ExtractOnly base xs := by
  simp only [ExtractOnly, List.mem_cons]
  constructor
  · intro good
    exact ⟨good _ _ (.inl rfl), fun p w h => good p w (.inr h)⟩
  · intro ⟨first, more⟩ p w h
    rcases h with h | h
    · cases h
      exact first
    · exact more p w h
@[local simp] private theorem read_only {base ptr : Addr} {width : Width} {xs : List Access} :
    ExtractOnly base (.read ptr width :: xs) ↔ ExtractOnly base xs := by
  simp [ExtractOnly]
@[local simp] private theorem write_only {base ptr : Addr} {width : Width} {xs : List Access} :
    ExtractOnly base (.write ptr width :: xs) ↔ ExtractOnly base xs := by
  simp [ExtractOnly]
@[local simp] private theorem event_nil {base : Addr} : ExtractOnly base [] := by simp [ExtractOnly]

@[local simp] private theorem entry_addr (b : Addr) : routineAddress b entry = b := by
  change b + 0#64 = b
  simp
@[local simp] private theorem extract_addr (b : Addr) : routineAddress b extract = b + 304#64 := rfl
@[local simp] private theorem expand_addr (b : Addr) : routineAddress b expand = b + 320#64 := rfl
@[local simp] private theorem key_addr (b : Addr) : routineAddress b key = b + 816#64 := rfl
@[local simp] private theorem finish_addr (b : Addr) : routineAddress b finish = b + 992#64 := rfl
@[local simp] private theorem sha_addr (b : Addr) : shaAddress b = b + (-2912 : Addr) := rfl

@[local simp] private theorem delta (base x y : Addr) : (base + x) - (base + y) = x - y := by
  have same : (x - y) + (base + y) = base + x := by
    rw [BitVec.add_comm base y, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_comm]
  rw [← same, BitVec.add_sub_cancel]
@[local simp] private theorem delta_zero (base y : Addr) : base - (base + y) = -y := by
  simpa using delta base 0 y

private theorem sha_distance (j : Nat) (small : j ≤ 1046) :
    490 ≤ ((-2912 : Addr) + BitVec.ofNat 64 j - 320#64).toNat := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 490 ≤ (18446744073709551296 + ((18446744073709548704 + j % 18446744073709551616)
    % 18446744073709551616)) % 18446744073709551616
  omega

private theorem sha_outside (b pc : Addr) (off : (pc - shaAddress b).toNat ≤ codeEnd) :
    expand.image.size ≤ (pc - routineAddress b expand).toNat := by
  let j := (pc - shaAddress b).toNat
  have position : pc = shaAddress b + BitVec.ofNat 64 j := (address_reconstruct (shaAddress b) pc).symm
  rw [position]
  simp only [sha_addr, expand_addr, BitVec.add_assoc, delta]
  exact sha_distance j off

private theorem sha_path_good {b : Addr} {s out : CPU} {code : List Instruction}
    (h : ImageExecution (shaAddress b) s code out) : Good b (shaInstructionEvents code s) := by
  induction h with
  | nil => exact good_nil b
  | @cons s out i tail decoded last rest ih =>
    have bound := (decodeAt_range decoded).2
    have outside := sha_outside b s.pc (by omega)
    rw [shaInstructionEvents, good_cons, Instruction.observations, fetch_only]
    refine ⟨⟨outside, ?_⟩, ih⟩
    cases i.op <;> simp [Crypto.RISCV64.Op.accesses]

private theorem sha_good {b : Addr} {s : CPU} {msg : ByteList} {n : Nat}
    (c : CallerEntry (shaAddress b) s msg n) : Good b (shaInstructionEvents (callCode msg.bytes.size) s) := by
  obtain ⟨inputs, _⟩ := c.decoded_layout
  obtain ⟨out, constructed, _⟩ := serial_sha256 (shaAddress b) s msg.bytes inputs c.output_outside
  exact sha_path_good constructed.decoded

private theorem good_cycle {b pc : Addr} (src dst : Addr) (words exits : Bool)
    (safe : ∀ j : Nat, j ≤ 42 → expand.image.size ≤
      ((pc + BitVec.ofNat 64 j) - routineAddress b expand).toNat) :
    Good b (copyCycleEvents words pc src dst exits) := by
  have atZero := safe 0 (by decide)
  change expand.image.size ≤ ((pc + 0#64) - routineAddress b expand).toNat at atZero
  rw [BitVec.add_zero] at atZero
  cases words <;> cases exits
  · change Good b [[.fetch pc 4], [.fetch (pc + 4#64) 4, .read src .byte], [.fetch (pc + 4#64 + 4#64) 4, .write dst .byte], [.fetch (pc + 4#64 + 8#64) 2], [.fetch (pc + 4#64 + 10#64) 2], [.fetch (pc + 4#64 + 12#64) 2], [.fetch (pc + 4#64 + 14#64) 2]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true,
      read_only, write_only, BitVec.add_assoc]
    repeat first | exact atZero | exact safe _ (by decide) | apply And.intro
  · change Good b [[.fetch pc 4]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true]
    exact atZero
  · change Good b [[.fetch pc 2], [.fetch (pc + 2#64) 4], [.fetch (pc + 6#64) 4, .read src .double], [.fetch (pc + 6#64 + 4#64) 4, .write dst .double], [.fetch (pc + 6#64 + 8#64) 2], [.fetch (pc + 6#64 + 10#64) 2], [.fetch (pc + 6#64 + 12#64) 2], [.fetch (pc + 6#64 + 14#64) 2]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true, read_only, write_only, BitVec.add_assoc]
    repeat first | exact atZero | exact safe _ (by decide) | apply And.intro
  · change Good b [[.fetch pc 2], [.fetch (pc + 2#64) 4]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true]
    repeat first | exact atZero | exact safe _ (by decide) | apply And.intro

private theorem copy_taken_good {b pc : Addr} (src dst : Addr) (words : Bool) (n : Nat)
    (safe : ∀ j : Nat, j ≤ 42 → expand.image.size ≤
      ((pc + BitVec.ofNat 64 j) - routineAddress b expand).toNat) :
    Good b (takenCopyEvents words pc src dst n) := by
  induction n generalizing src dst with
  | zero => exact good_nil b
  | succ n ih => exact good_append.mpr ⟨ih _ _, good_cycle _ _ _ _ safe⟩

private theorem copy_loop_good {b pc : Addr} (src dst : Addr) (words : Bool) (n : Nat)
    (safe : ∀ j : Nat, j ≤ 42 → expand.image.size ≤
      ((pc + BitVec.ofNat 64 j) - routineAddress b expand).toNat) :
    Good b (copyLoopEvents words pc src dst n) :=
  good_append.mpr ⟨copy_taken_good _ _ _ _ safe, good_cycle _ _ _ _ safe⟩

private theorem copy_entry_good (b src dst : Addr) (n : Nat) :
    Good b (copyPayloadEvents (routineAddress b entry + 0xda#64) src dst n) := by
  unfold copyPayloadEvents
  rw [good_append]
  constructor <;> apply copy_loop_good <;> intro j bound
  all_goals
    simp only [entry_addr, expand_addr, BitVec.add_assoc, delta]
    change 490 ≤ _
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem copy_key_good (b src dst : Addr) (n : Nat) :
    Good b (copyPayloadEvents (routineAddress b key + 0x54#64) src dst n) := by
  unfold copyPayloadEvents
  rw [good_append]
  constructor <;> apply copy_loop_good <;> intro j bound
  all_goals
    simp only [key_addr, expand_addr, BitVec.add_assoc, delta]
    change 490 ≤ _
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem entry_front_good {b : Addr} {s : CPU}
    (pc : s.pc = routineAddress b entry) (capacity : Addr) :
    Good b (entryFrontEvents b s capacity) := by
  unfold entryFrontEvents guardEvents
  rw [pc]
  split <;>
    simp [capacityEvents, prologueEvents, spillEvents, frameSlots, BitVec.add_assoc] <;>
    decide +kernel

private theorem inner_good (b : Addr) (s : CPU) (message : ByteList) :
    Good b (entryInnerEvents b s message) := by
  unfold entryInnerEvents
  simp only [good_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, copy_entry_good _ _ _ _⟩
  · simp [innerHeaderEvents, BitVec.add_assoc]; decide +kernel
  · simp [innerMaskEvents, BitVec.add_assoc]; decide +kernel
  · simp [padEvents, padWordEvents, BitVec.add_assoc]; decide +kernel
  · simp [messageCopySetupEvents, BitVec.add_assoc]; decide +kernel

private theorem key_good {b : Addr} {s : CPU} {input : ByteList} {events : List (List Access)}
    (pc : s.pc = routineAddress b key) (h : KeyTrace b s input events) : Good b events := by
  have front : Good b (keyPrefixEvents b s) := by
    unfold keyPrefixEvents
    rw [pc]
    simp [prologueEvents, spillEvents, frameSlots, keyArgumentEvents, keyClearEvents,
      List.range_succ, BitVec.add_assoc] ; decide +kernel
  have exit : Good b (keyExitEvents b s) := by
    simp [keyExitEvents, epilogueEvents, spillEvents, frameSlots, BitVec.add_assoc] ; decide +kernel
  by_cases long : 64 < input.bytes.size
  · simp only [KeyTrace, if_pos long] at h
    obtain ⟨call, _, spec, _, _, _, _, rfl⟩ := h
    simp only [good_append]
    refine ⟨⟨⟨⟨front, ?_⟩, ?_⟩, sha_good spec⟩, exit⟩
    · simp [keyTestEvents, BitVec.add_assoc]; decide +kernel
    · simp [finishOuterSetupEvents, BitVec.add_assoc]; decide +kernel
  · simp only [KeyTrace, if_neg long] at h
    rw [h]
    simp only [good_append]
    refine ⟨⟨⟨⟨front, ?_⟩, copy_key_good _ _ _ _⟩, ?_⟩, exit⟩
    · simp [shortKeySetupEvents, keyTestEvents, BitVec.add_assoc]; decide +kernel
    · simp [BitVec.add_assoc]; decide +kernel

private theorem finish_good {b : Addr} {s : CPU} {inner : ByteList} {k0 : HmacKeyBlock}
    {events : List (List Access)} (pc : s.pc = routineAddress b finish)
    (h : FinishTrace b s inner k0 events) : Good b events := by
  obtain ⟨outer, _, first, second, _, _, _, rfl⟩ := h
  rw [pc]
  simp only [good_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, sha_good first⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, sha_good second⟩, ?_⟩
  · simp [prologueEvents, spillEvents, frameSlots, BitVec.add_assoc]; decide +kernel
  · simp [finishInnerSetupEvents, BitVec.add_assoc]; decide +kernel
  · simp [finishHeaderEvents, BitVec.add_assoc]; decide +kernel
  · simp [finishMaskEvents, BitVec.add_assoc]; decide +kernel
  · simp [padEvents, padWordEvents, BitVec.add_assoc]; decide +kernel
  · simp [finishOuterSetupEvents, BitVec.add_assoc]; decide +kernel
  · simp [epilogueEvents, spillEvents, frameSlots, BitVec.add_assoc]; decide +kernel

private theorem entry_good {b : Addr} {s : CPU} {salt msg : ByteList} {capacity : Nat}
    {events : List (List Access)} (pc : s.pc = routineAddress b entry)
    (h : EntryTrace b s salt msg capacity events) : Good b events := by
  have front := entry_front_good pc (BitVec.ofNat 64 capacity)
  have returns : Good b (entryReturnEvents b s) := by
    simp [entryReturnEvents, epilogueEvents, spillEvents, frameSlots,
      BitVec.add_assoc] ; decide +kernel
  by_cases small : capacity < 96 + msg.bytes.size
  · simp only [EntryTrace, if_pos small] at h
    rw [h, entrySmallEvents, good_append]
    exact ⟨front, returns⟩
  · simp only [EntryTrace, if_neg small] at h
    obtain ⟨fs, prepared, last, prep, fpc, _, _, _, _, ftrace, hevents⟩ := h
    obtain ⟨called, following, keyEvents, kpc, _, _, _, ktrace, _, _, _, hprep⟩ := prep
    rw [hevents, hprep, entryBeforeKeyEvents, entrySuccessReturnEvents]
    simp only [good_append]
    refine ⟨⟨⟨⟨⟨⟨front, ?_⟩, key_good kpc ktrace⟩, inner_good _ following _⟩,
      ?_⟩, finish_good fpc ftrace⟩, ?_, returns⟩
    · simp [BitVec.add_assoc]; decide +kernel
    · simp [entryFinishSetupEvents, BitVec.add_assoc]; decide +kernel
    · simp; decide +kernel

theorem extract_trace_owned {b : Addr} (c : ExtractInvocation b) {inner : List (List Access)}
    (h : EntryTrace b (extractCallee b c.state) c.salt c.ikm c.capacity inner) :
    ∀ e ∈ c.events inner, ExtractOnly b e := by
  change Good b (c.events inner)
  unfold ExtractInvocation.events
  simp only [good_append]
  refine ⟨⟨?_, entry_good rfl h⟩, ?_⟩
  · simp [extractEntryEvents, BitVec.add_assoc]; decide +kernel
  · simp [extractReturnEvents, BitVec.add_assoc]; decide +kernel

end Discv5.Imported.HKDFExtract.RISCV64.User
