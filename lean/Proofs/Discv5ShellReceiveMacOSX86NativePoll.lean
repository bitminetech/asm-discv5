import Proofs.Discv5ShellReceiveMacOSX86Native
import Proofs.Discv5ShellReceiveMacOSX86PairFlags
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive (Event ReceiveRequest ReceiveReply validError received)
open MacOSWait (WaitPlan)

/-- An armed poll waits indefinitely for two descriptors. A poll wake on
the private queue can be a registration failure rather than timer activation.
Only the exact POLLIN word on that queue carries activation evidence. -/
inductive PairPollResult (due origin : Nat) where
  | error (errno : UInt32) (positive : validError .macos errno)
  | socket (flags queue : BitVec 16) (ready : flags ≠ 0)
  | elapsed (tick : Nat) (ordered : origin ≤ tick)
      (activated : due ≤ tick % MacOSAbsoluteClock.modulus)
  | unreliableQueue (flags : BitVec 16) (nonzero : flags ≠ 0) (notReadable : flags ≠ 1)
  | pending
  | canceled

def PairPollResult.words {due origin : Nat} : PairPollResult due origin → Option (BitVec 16 × BitVec 16)
  | .socket flags queue _ => some (flags, queue)
  | .elapsed .. => some (0, 1)
  | .unreliableQueue flags _ _ => some (0, flags)
  | .error .. | .pending | .canceled => none

/-- POSIX poll counts descriptors with nonzero returned revents. -/
def readyDescriptorCount (socket queue : BitVec 16) : Val :=
  (if socket = 0 then 0 else 1) + (if queue = 0 then 0 else 1)

def PairPollResult.result {due origin : Nat} (result : PairPollResult due origin) : Option Val :=
  match result with
  | .error .. => some 0xffffffff#64
  | .pending | .canceled => none
  | .socket flags queue _ => some (readyDescriptorCount flags queue)
  | .elapsed .. | .unreliableQueue .. => some 1

theorem returned_pair_positive {due origin : Nat} (native : PairPollResult due origin)
    (words : BitVec 16 × BitVec 16) (returned : native.words = some words) :
    native.result = some (readyDescriptorCount words.1 words.2) ∧
      0 < (readyDescriptorCount words.1 words.2).toNat := by
  cases native with
  | socket socket queue ready =>
    cases returned
    by_cases zero : queue = 0#16 <;> simp [PairPollResult.result, readyDescriptorCount, show socket ≠ 0#16 from ready, zero]
  | elapsed =>
    cases returned
    change some (1 : Val) = some _ ∧ _
    decide
  | unreliableQueue flags nonzero notReadable =>
    cases returned
    simp [PairPollResult.result, readyDescriptorCount, show flags ≠ 0#16 from nonzero]
  | error | pending | canceled => cases returned

def writePairPoll (memory : Mem) (fds : Val) (socket queue : BitVec 16) : Mem :=
  (memory.writeSize .w (fds + 6) (socket.zeroExtend 64)).writeSize
    .w (fds + 14) (queue.zeroExtend 64)

private theorem read_poll_word (memory : Mem) (address : Val) (word : BitVec 16) :
    (memory.writeSize .w address (word.zeroExtend 64)).readSize .w address =
      word.zeroExtend 64 := by
  have byte0 : (memory.writeN address (word.zeroExtend 64) 2).read address =
      (word.zeroExtend 64).setWidth 8 := by
    simpa using Discv5.Bucket.X86_64.read_written_byte memory address (word.zeroExtend 64)
      2 0 (by decide) (by decide)
  have byte1 : (memory.writeN address (word.zeroExtend 64) 2).read (address + 1#64) =
      ((word.zeroExtend 64) >>> 8).setWidth 8 := by
    exact Discv5.Bucket.X86_64.read_written_byte memory address (word.zeroExtend 64)
      2 1 (by decide) (by decide)
  simp only [Mem.writeSize, Mem.readSize, Size.bytes]
  rw [Mem.readN]
  rw [byte0, Mem.readN]
  have byte1' : (memory.writeN address (word.zeroExtend 64) 2).read (address + 1) =
      ((word.zeroExtend 64) >>> 8).setWidth 8 := byte1
  rw [byte1']
  change ((0#64 <<< 8 ||| (((word.zeroExtend 64) >>> 8).setWidth 8).setWidth 64) <<< 8 |||
      ((word.zeroExtend 64).setWidth 8).setWidth 64) = word.zeroExtend 64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, BitVec.getLsbD_ushiftRight]
  by_cases small : i < 8
  · simp [small, show i < 16 by omega, hi]
  · by_cases middle : i < 16
    · have atLeast : 8 ≤ i := by omega
      simp [small, middle, atLeast, show i - 8 < 8 by omega,
        show i - 8 < 64 by omega, hi]
    · have atLeast : 8 ≤ i := by omega
      simp [small, atLeast, show ¬i - 8 < 8 by omega, hi,
        BitVec.getLsbD_of_ge word i (by omega)]

theorem pair_poll_written_words (memory : Mem) (fds : Val) (socket queue : BitVec 16) :
    (writePairPoll memory fds socket queue).readSize .w (fds + 6) = socket.zeroExtend 64 ∧
    (writePairPoll memory fds socket queue).readSize .w (fds + 14) = queue.zeroExtend 64 := by
  unfold writePairPoll
  constructor
  · rw [show ((memory.writeSize .w (fds + 6) (socket.zeroExtend 64)).writeSize .w (fds + 14)
        (queue.zeroExtend 64)).readSize .w (fds + 6) =
      (memory.writeSize .w (fds + 6) (socket.zeroExtend 64)).readSize .w (fds + 6) by
      apply Mem.readN_congr
      intro i inside
      apply Discv5.Bucket.X86_64.writeN_outside
      intro j below
      change i < 2 at inside
      change j < 2 at below
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> bv_normalize]
    exact read_poll_word _ _ _
  · exact read_poll_word _ _ _

def wantsSelect (socket queue : BitVec 16) : Bool := socket == 0 && queue != 1

theorem fallback_characterization {due origin : Nat} (native : PairPollResult due origin)
    {words : BitVec 16 × BitVec 16} (returned : native.words = some words) :
    wantsSelect words.1 words.2 = true ↔
      ∃ flags nonzero notReadable, native = .unreliableQueue flags nonzero notReadable := by
  cases native with
  | socket socket queue ready =>
    cases returned
    simp [wantsSelect, show socket ≠ 0#16 from ready]
  | elapsed =>
    cases returned
    simp [wantsSelect]
  | unreliableQueue flags nonzero notReadable =>
    cases returned
    simp [wantsSelect, show flags ≠ 1#16 from notReadable]
    exact nonzero
  | error | pending | canceled => cases returned

/-- The two words written by the native poll drive the actual fetched
branch block, with no dependency on the return count beyond success. -/
theorem pair_poll_routes (s : Cpu) (socket queue : BitVec 16)
    (live : s.ms = none) (common : canonical (s.rip + 202) = true) :
    let returned := {s with mem := writePairPoll s.mem (s.regs.rsp + 152) socket queue}
    (pairFlagsRun returned).rip =
      if wantsSelect socket queue then s.rip + 33 else s.rip + 202 := by
  dsimp only
  rw [pair_flags_route {s with mem := writePairPoll s.mem (s.regs.rsp + 152) socket queue} live common]
  dsimp only
  have words := pair_poll_written_words s.mem (s.regs.rsp + 152) socket queue
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at words
  have a : (writePairPoll s.mem (s.regs.rsp + 152) socket queue).readSize .w (s.regs.rsp + 158) = socket.zeroExtend 64 := words.1
  have b : (writePairPoll s.mem (s.regs.rsp + 152) socket queue).readSize .w (s.regs.rsp + 166) = queue.zeroExtend 64 := words.2
  rw [a, b]
  have wideNat (word : BitVec 16) : (word.zeroExtend 64).toNat = word.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  have widen (word : BitVec 16) :
      Value.trunc .w (word.zeroExtend 64) = word.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc, Size.mask, BitVec.toNat_and]
    change (word.zeroExtend 64).toNat &&& (2^16 - 1) = (word.zeroExtend 64).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by simpa only [wideNat] using word.isLt)
  have socketTest : Value.isZero .d (Value.trunc .w (socket.zeroExtend 64)) = (socket == 0) := by
    rw [widen]
    apply Bool.eq_iff_iff.mpr
    simp only [Value.isZero, Value.trunc, Size.mask, beq_iff_eq]
    have narrow : (socket.zeroExtend 64 &&& 4294967295#64) = socket.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and]
      change (socket.zeroExtend 64).toNat &&& (2^32 - 1) = (socket.zeroExtend 64).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.mod_eq_of_lt
      simpa only [wideNat] using Nat.lt_trans socket.isLt (by decide : 2^16 < 2^32)
    change (socket.zeroExtend 64 &&& 4294967295#64) = 0 ↔ socket = 0
    rw [narrow]
    constructor <;> intro equality <;> apply BitVec.eq_of_toNat_eq
    · simpa only [wideNat, BitVec.toNat_ofNat] using congrArg BitVec.toNat equality
    · simpa only [wideNat, BitVec.toNat_ofNat] using congrArg BitVec.toNat equality
  have queueTest : (Value.trunc .w (queue.zeroExtend 64) != 1) = (queue != 1) := by
    rw [widen]
    apply congrArg (!·)
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor <;> intro equality <;> apply BitVec.eq_of_toNat_eq
    · simpa only [wideNat, BitVec.toNat_ofNat] using congrArg BitVec.toNat equality
    · simpa only [wideNat, BitVec.toNat_ofNat] using congrArg BitVec.toNat equality
  rw [socketTest, queueTest]
  rfl

def pollCompletion {due origin : Nat} (native : PairPollResult due origin)
    (request : ReceiveRequest) (reply : ReceiveReply) : Option Event :=
  match native with
  | .error errno _ => some (nativeIdle errno)
  | .socket .. => some (received .macos request reply)
  | .elapsed .. => some (.idle 0)
  | .unreliableQueue .. | .pending | .canceled => none

theorem poll_completion {due origin : Nat} (native : PairPollResult due origin)
    (request : ReceiveRequest) (reply : ReceiveReply) (valid : reply.Valid .macos request)
    {event : Event} (returned : pollCompletion native request reply = some event) :
    Completion request (.timer due) origin event := by
  cases native with
  | error errno positive =>
    cases returned
    exact .pollError errno positive
  | socket flags queue ready =>
    cases returned
    have readyWord : UInt16.ofBitVec flags ≠ 0 := by
      intro zero
      exact ready (congrArg UInt16.toBitVec zero)
    exact .socket (UInt16.ofBitVec flags) readyWord reply valid
  | elapsed tick ordered activated =>
    cases returned
    exact .timerElapsed due tick rfl ordered activated
  | unreliableQueue | pending | canceled => cases returned

end Discv5.ShellReceive.MacOS.X86_64
