import ImportedProofs.Discv5RandomX86_64.Schedule
import ImportedProofs.Discv5RandomX86_64.Spills
import ImportedProofs.Discv5RandomX86_64.Trace

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (locals privateStack)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
attribute [local irreducible] Mem.readSize Mem.writeSize

structure LoopResult (base : Val) (orig s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = base + 168#64
  forward : t.flags.df = false
  stackAt : stack t = locals orig
  statePtr : t.regs.get .rbx = orig.regs.get .rdi
  spill : ∀ off, 104 ≤ off → off + 8 ≤ 152 →
    t.mem.readSize .q (locals orig + BitVec.ofNat 64 off) =
      s.mem.readSize .q (locals orig + BitVec.ofNat 64 off)
  countValue : counterWord t = Reference.finalCounter (counterWord s) (remaining s)
  bytes : ∀ i < remaining s, t.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i) =
    (Reference.outputByte (sourceKey s) (counterWord s) i).toBitVec
  frame : ∀ p, ¬(privateStack orig).Contains p → ¬(countState orig).Contains p →
    (∀ i < remaining s, p ≠ s.regs.get .rbp + BitVec.ofNat 64 i) → t.mem.read p = s.mem.read p

theorem loop_location {base orig s t consumed} (before : LoopAt base orig s consumed)
    (after : LoopAt base orig t (consumed + chunk s)) :
    t.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 (chunk s) := by
  rw [after.dst,before.dst,at_offset]

theorem loop_remaining {base orig s t consumed} (before : LoopAt base orig s consumed)
    (after : LoopAt base orig t (consumed + chunk s)) :
    remaining t = remaining s - chunk s := by
  have a := before.left
  have b := after.left
  unfold remaining
  omega

theorem Iteration.sameKey {base sha d authority orig s digest next consumed events}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (iter : Iteration base sha d authority orig s digest next consumed events) :
    sourceKey next = sourceKey s := by
  funext i
  have before : key s = (keyState orig).base := by simp [key,keyState,loop.statePtr]
  have after : key next = (keyState orig).base := by simp [key,keyState,iter.progress.statePtr]
  unfold sourceKey
  rw [before,after]
  have onKey := caller_region_contains_offset (keyState orig) entry.keyValid i.val i.isLt
  exact iter.frame _ (fun onWrite => entry.separate _ onWrite (Or.inr (Or.inr (Or.inr onKey))))

theorem loop_exec {base sha d authority orig s consumed}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (loaded : Loaded base d s.mem) (shaLoaded : ImageLoaded sha s.mem) :
    ∃ t, Serial base sha d orig authority s (publicLoop base sha orig consumed (remaining s)) t ∧
      LoopResult base orig s t := by
  generalize limitEq : remaining s = limit
  induction limit using Nat.strong_induction_on generalizing s consumed with
  | h n ih =>
    have checked : canonical (s.rip + 145#64) = true := by
      rw [loop.pc,BitVec.add_assoc]
      exact public_pc entry 168 (by decide)
    by_cases stop : s.regs.get .r12 = 0
    · obtain ⟨path,own⟩ := tests_path entry loop.live loop.forward loop.pc loaded
      have branches := test_result s loop.live checked
      simp only [if_pos stop] at branches
      have nzero : remaining s = 0 := by simp [remaining,stop]
      refine ⟨testResult s,?_,?_⟩
      · rw [publicLoop,dif_pos (limitEq.symm.trans nzero)]
        simpa only [List.append_nil] using Serial.localRun path own (Serial.done (testResult s))
      · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [branches]; exact loop.live
        · rw [branches]; change s.rip + 145#64 = _
          rw [loop.pc,BitVec.add_assoc]; rfl
        · rw [branches]; exact loop.forward
        · rw [branches]; exact loop.stackAt
        · rw [branches]; exact loop.statePtr
        · intro off start finish
          rw [branches]
          rfl
        · rw [branches,nzero]; simp [counterWord,counter,tested,Reference.finalCounter,Reference.blockCount]
        · intro i h
          omega
        · intro p _ _ _
          rw [branches]
          rfl
    · have positive : 0 < remaining s := by
        by_contra! zero
        apply stop
        apply BitVec.eq_of_toNat_eq
        change remaining s = 0
        omega
      obtain ⟨digest,next,hash,iter⟩ := iteration_exists entry loop stop loaded shaLoaded
      have nextN := loop_remaining loop iter.progress
      have progress : remaining next < n := by
        rw [← limitEq,nextN]
        exact Reference.chunk_decreases _ positive
      have nextAddr := loop_location loop iter.progress
      have nbound : remaining s < 2^64 := (s.regs.get .r12).isLt
      have ncap : chunk s ≤ remaining s := Nat.min_le_left ..
      obtain ⟨t,rest,result⟩ := ih (remaining next) progress iter.progress
        (wrapper_still_loaded entry loaded iter.frame) (sha_still_loaded entry shaLoaded iter.frame) rfl
      have c := iter.nextCounter entry loop
      have k := iter.sameKey entry loop
      refine ⟨t,?_,result.live,result.pc,result.forward,result.stackAt,
        result.statePtr,?_,?_,?_,?_⟩
      · have pub := iter.public entry loop
        rw [publicLoop,dif_neg (Nat.ne_of_gt (limitEq ▸ positive))]
        have nextShape : (next.regs.get .r12).toNat = remaining s - chunk s := nextN
        simpa only [pub.1,pub.2,nextShape,chunk,← limitEq,remaining] using iter.serial rest
      · intro off start finish
        exact (result.spill off start finish).trans (iter.spill entry loop off start finish)
      · rw [result.countValue,c,nextN,Reference.finalCounter_step _ _ positive]
        rfl
      · intro i inside
        by_cases here : i < chunk s
        · have notCount : ¬(countState orig).Contains (s.regs.get .rbp + BitVec.ofNat 64 i) := by
            intro count
            exact entry.separateState _ ⟨count,output_byte_available entry loop.dst loop.left i here⟩
          have outside : ¬(privateStack orig).Contains (s.regs.get .rbp + BitVec.ofNat 64 i) := by
            intro h
            exact entry.separateStackOutput _ ⟨h,output_byte_available entry loop.dst loop.left i here⟩
          have different (j : Nat) (later : j < remaining next) :
              s.regs.get .rbp + BitVec.ofNat 64 i ≠ next.regs.get .rbp + BitVec.ofNat 64 j := by
            rw [nextAddr,at_offset]
            exact distinct_offsets _ _ _ (by omega) (by omega) (by omega)
          rw [result.frame _ outside notCount different]
          exact iter.outputChunk i here
        · have j : i - chunk s < remaining next := by omega
          have address : s.regs.get .rbp + BitVec.ofNat 64 i =
              next.regs.get .rbp + BitVec.ofNat 64 (i - chunk s) := by
            rw [nextAddr,at_offset,show chunk s + (i-chunk s) = i by omega]
          have full : chunk s = 32 := by
            have split : ¬ i < min (remaining s) 32 := here
            change min (remaining s) 32 = 32
            omega
          rw [address,result.bytes _ j,k,c]
          rw [show i = 32 + (i - chunk s) by omega,Reference.outputByte_tail]
          simp only [Nat.add_sub_cancel_left,full]
          rfl
      · intro p outside notCount noWrite
        rw [result.frame p outside notCount,iter.outputFrame entry loop p outside notCount]
        · intro i fits
          exact noWrite i (by omega)
        · intro j fits
          rw [nextAddr,at_offset]
          exact noWrite (chunk s + j) (by omega)

end Discv5.Random.X86_64
