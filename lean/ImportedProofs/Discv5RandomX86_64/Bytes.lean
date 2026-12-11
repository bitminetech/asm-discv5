import ImportedProofs.Discv5RandomX86_64.Iteration

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Copy.X86_64 (readBytes writeBytes readBytes_length writeBytes_frame)
open Discv5.Reseed.X86_64 (locals privateStack geometry read_word_congr)
open Crypto.ARM64.Imported (caller_region_contains_offset)
attribute [local irreducible] Mem.readSize Mem.writeSize

theorem at_offset (base : Val) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem distinct_offsets (base : Val) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (different : a ≠ b) : base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro same
  have reduced := congrArg (fun p : Val => (p-base).toNat) same
  simp only [Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at reduced
  exact different reduced

theorem readBytes_at (m : Mem) (src : Val) (n i : Nat) (bound : i < n) :
    (readBytes m src n)[i]'(by rwa [readBytes_length]) = m.read (src + BitVec.ofNat 64 i) := by
  induction n generalizing src i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      simp only [readBytes,List.getElem_cons_succ]
      rw [ih _ i (by omega)]
      change m.read (src + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
      rw [at_offset]
      rw [Nat.add_comm]

theorem writeBytes_at (m : Mem) (dst : Val) (xs : List (BitVec 8)) (i : Nat)
    (bound : i < xs.length) (valid : xs.length ≤ 2^64) :
    (writeBytes m dst xs).read (dst + BitVec.ofNat 64 i) = xs[i] := by
  induction xs generalizing m dst i with
  | nil => simp at bound
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [writeBytes,List.getElem_cons_zero]
      change (writeBytes (m.write dst b) (dst + 1#64) rest).read (dst + 0#64) = b
      rw [BitVec.add_zero,writeBytes_frame,Mem.read_write_same]
      intro j hj eq
      apply distinct_offsets dst 0 (1+j) (by decide) (by simp at valid; omega) (by omega)
      exact (BitVec.add_zero dst).trans (eq.trans (at_offset dst 1 j))
    | succ i =>
      simp only [writeBytes,List.getElem_cons_succ]
      rw [show (i+1 : Nat) = 1+i by omega,← at_offset]
      apply ih
      simp at valid
      omega

theorem Iteration.outputChunk {base sha d authority orig s digest next consumed events}
    (iter : Iteration base sha d authority orig s digest next consumed events)
    (i : Nat) (bound : i < chunk s) :
    next.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i) =
      (Reference.outputByte (sourceKey s) (counterWord s) i).toBitVec := by
  have small : i < 32 := by have cap := Nat.min_le_right (s.regs.get .r12).toNat 32; exact Nat.lt_of_lt_of_le bound cap
  rw [iter.exactCopy,writeBytes_at,readBytes_at,iter.readDigest i small,
    Reference.outputByte_first _ _ _ small]
  all_goals first
    | exact bound
    | simpa only [readBytes_length] using bound
    | simpa only [readBytes_length] using Nat.le_of_lt (chunk_lt s)

theorem Iteration.outputFrame {base sha d authority orig s digest next consumed events}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (iter : Iteration base sha d authority orig s digest next consumed events)
    (p : Val) (outside : ¬(privateStack orig).Contains p) (notCount : ¬(countState orig).Contains p)
    (notCopied : ∀ i < chunk s, p ≠ s.regs.get .rbp + BitVec.ofNat 64 i) :
    next.mem.read p = s.mem.read p := by
  have target : canonical (s.rip + 145#64) = true := by
    rw [loop.pc,BitVec.add_assoc]
    exact public_pc entry 168 (by decide)
  have checked := test_result s loop.live target
  have tLive : (testResult s).ms = none := by rw [checked]; exact loop.live
  have tSP : stack (testResult s) = locals orig := by rw [checked]; exact loop.stackAt
  have tState : (testResult s).regs.get .rbx = orig.regs.get .rdi := by rw [checked]; exact loop.statePtr
  have tMem : (testResult s).mem = s.mem := by rw [checked]; rfl
  rw [iter.exactCopy,writeBytes_frame]
  · rw [sha_memory entry tLive tSP iter.child.result p outside,
      child_frame entry tLive tSP tState p outside notCount,tMem]
  · simpa only [readBytes_length] using notCopied

theorem Iteration.nextCounter {base sha d authority orig s digest next consumed events}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (iter : Iteration base sha d authority orig s digest next consumed events) :
    counterWord next = counterWord s + 1#64 := by
  have target : canonical (s.rip + 145#64) = true := by
    rw [loop.pc,BitVec.add_assoc]
    exact public_pc entry 168 (by decide)
  have checked := test_result s loop.live target
  have tLive : (testResult s).ms = none := by rw [checked]; exact loop.live
  have tSP : stack (testResult s) = locals orig := by rw [checked]; exact loop.stackAt
  have tState : (testResult s).regs.get .rbx = orig.regs.get .rdi := by rw [checked]; exact loop.statePtr
  have origin : counter s = (countState orig).base := by simp [counter,countState,loop.statePtr]
  have nextOrigin : counter next = counter s := by simp [counter,iter.progress.statePtr,loop.statePtr]
  have tOrigin : counter (testResult s) = counter s := by rw [checked]; rfl
  have tCount : counterWord (testResult s) = counterWord s := by rw [checked]; rfl
  unfold counterWord
  rw [nextOrigin]
  change next.mem.readSize .q (counter s) = counterWord s + 1#64
  have stable : next.mem.readSize .q (counter s) = (prepared (testResult s)).mem.readSize .q (counter s) := by
    apply read_word_congr
    intro j hj
    let p := counter s + BitVec.ofNat 64 j
    have inCount : (countState orig).Contains p := by
      unfold p
      rw [origin]
      exact caller_region_contains_offset _ entry.countValid _ hj
    have outside : ¬(privateStack orig).Contains p :=
      fun h => entry.separateStackCount p ⟨h,inCount⟩
    have notCopied (i : Nat) (hi : i < (readBytes digest.mem (stack digest + 64#64) (chunk s)).length) :
        p ≠ s.regs.get .rbp + BitVec.ofNat 64 i := by
      rw [readBytes_length] at hi
      intro eq
      exact entry.separateState p ⟨inCount,eq ▸ output_byte_available entry loop.dst loop.left i hi⟩
    rw [iter.exactCopy,writeBytes_frame _ _ _ _ notCopied, sha_memory entry tLive tSP iter.child.result p outside]
    change ((prepared (testResult s)).mem.writeSize .q (stack (testResult s) - 8#64) _).read p = _
    apply read_after_other_word
    intro k eq
    apply outside
    rw [eq,tSP]
    exact (geometry orig entry.stackBelow).returnInside.contained _
      (caller_region_contains_offset _ (geometry orig entry.stackBelow).returnValid _ k.isLt)
  rw [stable,← tOrigin,counter_updated _ tLive (source_outside entry tSP tState),tCount]

end Discv5.Random.X86_64
