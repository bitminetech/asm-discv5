import Proofs.Discv5DeriveKeysRISCV64SHAPath
import Proofs.HKDFSHA256.RISCV64ExtractSymbolicEqual

namespace Discv5.DeriveKeys.RISCV64.HashTrace
open Crypto.RISCV64 Crypto.Reference Crypto.HMACSHA256.RISCV64 Crypto.HKDFSHA256.RISCV64
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

def Good (base : Addr) (xs : List (List Access)) := ∀ e ∈ xs, SafeEvent base e

@[local simp] theorem good_nil (base : Addr) : Good base [] := by simp [Good]
@[local simp] theorem good_cons {base : Addr} {x : List Access} {xs : List (List Access)} :
    Good base (x :: xs) ↔ SafeEvent base x ∧ Good base xs := by
  simp only [Good, List.forall_mem_cons]
@[local simp] theorem good_append {base : Addr} {xs ys : List (List Access)} :
    Good base (xs ++ ys) ↔ Good base xs ∧ Good base ys := by
  simp only [Good, List.forall_mem_append]
@[local simp] theorem fetch_only {base pc : Addr} {width : Nat} {xs : List Access} :
    SafeEvent base (.fetch pc width :: xs) ↔
      secure (pc - base) = true ∧ SafeEvent base xs := by
  simp only [SafeEvent, List.mem_cons]
  constructor
  · intro good
    exact ⟨good _ _ (.inl rfl), fun p w h => good p w (.inr h)⟩
  · intro ⟨first, more⟩ p w h
    rcases h with h | h
    · cases h
      exact first
    · exact more p w h
@[local simp] theorem read_only {base ptr : Addr} {width : Width} {xs : List Access} :
    SafeEvent base (.read ptr width :: xs) ↔ SafeEvent base xs := by
  simp [SafeEvent]
@[local simp] theorem write_only {base ptr : Addr} {width : Width} {xs : List Access} :
    SafeEvent base (.write ptr width :: xs) ↔ SafeEvent base xs := by
  simp [SafeEvent]
@[local simp] theorem event_nil {base : Addr} : SafeEvent base [] := by simp [SafeEvent]

@[local simp] theorem entry_addr (b : Addr) : routineAddress b entry = b := by
  change b + 0#64 = b
  simp
@[local simp] theorem extract_addr (b : Addr) : routineAddress b extract = b + 304#64 := rfl
@[local simp] theorem key_addr (b : Addr) : routineAddress b key = b + 816#64 := rfl
@[local simp] theorem finish_addr (b : Addr) : routineAddress b finish = b + 992#64 := rfl

@[local simp] theorem delta (base x : Addr) : (base + x) - base = x := by
  bv_omega

private def sites (word : Bool) : List Addr :=
  if word then [0,2,6,10,14,16,18,20] else [0,4,8,12,14,16,18]

private def Loop (b pc : Addr) (word : Bool) : Prop :=
  ∀ j ∈ sites word, secure (pc + j - b) = true

private theorem loop_at (b x : Addr) (word : Bool)
    (ok : (sites word).all (fun j => secure (x + j)) = true) : Loop b (b + x) word := by
  intro j hj
  rw [BitVec.add_assoc, delta]
  exact List.all_eq_true.mp ok j hj

private theorem good_cycle {b pc : Addr} (src dst : Addr) (words exits : Bool)
    (safe : Loop b pc words) :
    Good b (copyCycleEvents words pc src dst exits) := by
  have atZero := safe 0#64 (by cases words <;> decide)
  rw [BitVec.add_zero] at atZero
  cases words <;> cases exits
  · change Good b [[.fetch pc 4], [.fetch (pc + 4#64) 4, .read src .byte], [.fetch (pc + 4#64 + 4#64) 4, .write dst .byte], [.fetch (pc + 4#64 + 8#64) 2], [.fetch (pc + 4#64 + 10#64) 2], [.fetch (pc + 4#64 + 12#64) 2], [.fetch (pc + 4#64 + 14#64) 2]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true,
      read_only, write_only, BitVec.add_assoc]
    repeat first | exact atZero | apply safe; decide +kernel | apply And.intro
  · change Good b [[.fetch pc 4]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true]
    exact atZero
  · change Good b [[.fetch pc 2], [.fetch (pc + 2#64) 4], [.fetch (pc + 6#64) 4, .read src .double], [.fetch (pc + 6#64 + 4#64) 4, .write dst .double], [.fetch (pc + 6#64 + 8#64) 2], [.fetch (pc + 6#64 + 10#64) 2], [.fetch (pc + 6#64 + 12#64) 2], [.fetch (pc + 6#64 + 14#64) 2]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true, read_only, write_only, BitVec.add_assoc]
    repeat first | exact atZero | apply safe; decide +kernel | apply And.intro
  · change Good b [[.fetch pc 2], [.fetch (pc + 2#64) 4]]
    simp only [good_cons, good_nil, fetch_only, event_nil, and_true]
    repeat first | exact atZero | apply safe; decide +kernel | apply And.intro

private theorem copy_taken_good {b pc : Addr} (src dst : Addr) (words : Bool) (n : Nat)
    (safe : Loop b pc words) :
    Good b (takenCopyEvents words pc src dst n) := by
  induction n generalizing src dst with
  | zero => exact good_nil b
  | succ n ih => exact good_append.mpr ⟨ih _ _, good_cycle _ _ _ _ safe⟩

private theorem copy_loop_good {b pc : Addr} (src dst : Addr) (words : Bool) (n : Nat)
    (safe : Loop b pc words) :
    Good b (copyLoopEvents words pc src dst n) :=
  good_append.mpr ⟨copy_taken_good _ _ _ _ safe, good_cycle _ _ _ _ safe⟩

private theorem copy_entry_good (b src dst : Addr) (n : Nat) :
    Good b (copyPayloadEvents (routineAddress b entry + 0xda#64) src dst n) := by
  unfold copyPayloadEvents
  rw [good_append]
  constructor <;> apply copy_loop_good
  all_goals
    simp only [entry_addr, BitVec.add_assoc]
    exact loop_at _ _ _ (by decide +kernel)

private theorem copy_key_good (b src dst : Addr) (n : Nat) :
    Good b (copyPayloadEvents (routineAddress b key + 0x54#64) src dst n) := by
  unfold copyPayloadEvents
  rw [good_append]
  constructor <;> apply copy_loop_good
  all_goals
    simp only [key_addr, BitVec.add_assoc]
    exact loop_at _ _ _ (by decide +kernel)

theorem copy_info_good (b src dst : Addr) (n : Nat) :
    Good b (copyPayloadEvents (routineAddress b expand + 0x72#64) src dst n) := by
  unfold copyPayloadEvents
  rw [good_append]
  constructor <;> apply copy_loop_good
  all_goals
    simp only [routineAddress, BitVec.add_assoc]
    exact loop_at _ _ _ (by decide +kernel)

theorem copy_out_good (b src dst : Addr) (n : Nat) :
    Good b (copyPayloadEvents (routineAddress b expand + 0x198#64) src dst n) := by
  unfold copyPayloadEvents
  rw [good_append]
  constructor <;> apply copy_loop_good
  all_goals
    simp only [routineAddress, BitVec.add_assoc]
    exact loop_at _ _ _ (by decide +kernel)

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

theorem key_good {b : Addr} {s : CPU} {input : ByteList} {events : List (List Access)}
    (pc : s.pc = routineAddress b key) (h : KeyTrace b s input events) : Good b events := by
  have front : Good b (keyPrefixEvents b s) := by
    unfold keyPrefixEvents
    rw [pc]
    simp [prologueEvents, spillEvents, frameSlots, keyArgumentEvents, keyClearEvents,
      List.range_succ, BitVec.add_assoc]; decide +kernel
  have exit : Good b (keyExitEvents b s) := by
    simp [keyExitEvents, epilogueEvents, spillEvents, frameSlots, BitVec.add_assoc]; decide +kernel
  obtain ⟨extent,h⟩ := h
  by_cases long : 64 < input.bytes.size
  · simp only [KeyTraceAt, if_pos long] at h
    obtain ⟨call, spec, _, _, _, _, rfl⟩ := h
    simp only [good_append]
    refine ⟨⟨⟨⟨front, ?_⟩, ?_⟩, sha_safe spec⟩, exit⟩
    · simp [keyTestEvents, BitVec.add_assoc]; decide +kernel
    · simp [finishOuterSetupEvents, BitVec.add_assoc]; decide +kernel
  · simp only [KeyTraceAt, if_neg long] at h
    rw [h]
    simp only [good_append]
    refine ⟨⟨⟨⟨front, ?_⟩, copy_key_good _ _ _ _⟩, ?_⟩, exit⟩
    · simp [shortKeySetupEvents, keyTestEvents, BitVec.add_assoc]; decide +kernel
    · simp [BitVec.add_assoc]; decide +kernel

theorem finish_good {b : Addr} {s : CPU} {inner : ByteList} {k0 : HmacKeyBlock}
    {events : List (List Access)} (pc : s.pc = routineAddress b finish)
    (h : FinishTrace b s inner k0 events) : Good b events := by
  obtain ⟨outer, _, first, second, _, _, _, rfl⟩ := h
  rw [pc]
  simp only [good_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, sha_safe first⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, sha_safe second⟩, ?_⟩
  · simp [prologueEvents, spillEvents, frameSlots, BitVec.add_assoc]; decide +kernel
  · simp [finishInnerSetupEvents, BitVec.add_assoc]; decide +kernel
  · simp [finishHeaderEvents, BitVec.add_assoc]; decide +kernel
  · simp [finishMaskEvents, BitVec.add_assoc]; decide +kernel
  · simp [padEvents, padWordEvents, BitVec.add_assoc]; decide +kernel
  · simp [finishOuterSetupEvents, BitVec.add_assoc]; decide +kernel
  · simp [epilogueEvents, spillEvents, frameSlots, BitVec.add_assoc]; decide +kernel

theorem entry_good {b : Addr} {s : CPU} {salt msg : ByteList} {capacity : Nat}
    {events : List (List Access)} (pc : s.pc = routineAddress b entry)
    (h : EntryTrace b s salt msg capacity events) : Good b events := by
  have front := entry_front_good pc (BitVec.ofNat 64 capacity)
  have returns : Good b (entryReturnEvents b s) := by
    simp [entryReturnEvents, epilogueEvents, spillEvents, frameSlots,
      BitVec.add_assoc]; decide +kernel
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

theorem extract_safe {b : Addr} (c : ExtractInvocation b) {inner : List (List Access)}
    (h : EntryTrace b (extractCallee b c.state) c.salt c.ikm c.capacity inner) :
    ∀ e ∈ c.events inner, SafeEvent b e := by
  change Good b (c.events inner)
  unfold ExtractInvocation.events
  simp only [good_append]
  refine ⟨⟨?_, entry_good rfl h⟩, ?_⟩
  · simp [extractEntryEvents, BitVec.add_assoc]; decide +kernel
  · simp [extractReturnEvents, BitVec.add_assoc]; decide +kernel

end Discv5.DeriveKeys.RISCV64.HashTrace
