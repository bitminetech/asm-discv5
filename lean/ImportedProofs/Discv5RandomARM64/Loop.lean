import ImportedProofs.Discv5RandomARM64.Next

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Reseed.ARM64 (Word wrapper_steps_trans)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

structure LoopEffect (base : Word) (s out : State) : Prop where
  pc : out.pc = base + 152#64
  live : out.status = .Running
  stack : out.sp = s.sp
  root : out.readReg64 .x19 = s.readReg64 .x19
  x18 : out.readReg64 .x18 = s.readReg64 .x18
  stable : returnStable out = returnStable s
  counter : out.mem.read64 (counterAddress s) =
    Reference.finalCounter (s.mem.read64 (counterAddress s)) (remaining s)
  outputBytes : ∀ i < remaining s,
    out.mem.read8 ((output s).base + BitVec.ofNat 64 i) =
      (Reference.outputByte (keyBytes s) (s.mem.read64 (counterAddress s)) i).toBitVec
  untouched : ∀ p, ¬ (scratch s).Contains p → ¬ (counterRegion s).Contains p →
    ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p

inductive LoopRun (base sha copy : Word) (calls : BranchWords) (fpcr : BitVec 32) : State → State → Prop where
  | zero {s} (empty : s.readReg64 .x21 = 0#64)
      (guard : Step (program base calls) s (afterGuard s)) :
      LoopRun base sha copy calls fpcr s (afterGuard s)
  | more {s mid out} {digestTrace copyTrace}
      (nonempty : s.readReg64 .x21 ≠ 0#64)
      (first : Iteration base sha copy calls s mid (message s) fpcr digestTrace copyTrace)
      (rest : LoopRun base sha copy calls fpcr mid out) : LoopRun base sha copy calls fpcr s out

theorem LoopRun.steps {base sha copy : Word} {calls : BranchWords} {fpcr : BitVec 32} {s out : State}
    (path : LoopRun base sha copy calls fpcr s out) : Steps (program base calls) s out := by
  induction path with
  | zero _ guard => exact .step guard (.refl _)
  | more _ first _ rest => exact wrapper_steps_trans first.actual rest

theorem chunk_before_tail {base : Word} {s mid : State} (first : BlockEffect base s mid)
    (cap : (output s).Valid) (i : Nat) (within : i < min (remaining s) 32) :
    ¬ (output mid).Contains ((output s).base + BitVec.ofNat 64 i) := by
  intro hit
  let n := min (remaining s) 32
  have fit : (output s).base.toNat + remaining s ≤ 2^64 := cap
  have size : n ≤ remaining s := Nat.min_le_left ..
  have rest : remaining mid = remaining s - n := first.remaining
  have start : (output mid).base = (output s).base + BitVec.ofNat 64 n := first.destination
  change i < n at within
  let p := (output s).base + BitVec.ofNat 64 i
  change (output mid).base.toNat ≤ p.toNat ∧ p.toNat < (output mid).base.toNat + remaining mid at hit
  have pos : 0 < remaining mid := by omega
  have addr : p.toNat = (output s).base.toNat + i := by
    unfold p
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : (output s).base.toNat + i < 2^64)]
  have startNat : (output mid).base.toNat = (output s).base.toNat + n := by
    rw [start, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by omega : (output s).base.toNat + n < 2^64)]
  omega

theorem finish_loop {base sha copy : Word} {calls : BranchWords} (fpcr : BitVec 32)
    (reloc : Relocations base sha copy calls) (s : State)
    (body : BodyAuthority base sha copy calls s) (pc : s.pc = base + 44#64) :
    ∃ out, LoopRun base sha copy calls fpcr s out ∧ LoopEffect base s out := by
  generalize lengthEq : remaining s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : s.readReg64 .x21 = 0#64
    · have zero : remaining s = 0 := congrArg BitVec.toNat empty
      have stopped : (afterGuard s).pc = base + 152#64 := by
        change s.pc + (if s.readReg64 .x21 = 0#64 then 108#64 else 4#64) = _
        rw [if_pos empty,pc,BitVec.add_assoc]
        rfl
      refine ⟨afterGuard s,.zero empty (guard_step pc body.live body.ownLoaded),
        ⟨stopped,body.live,rfl,rfl,rfl,rfl,?_,?_,fun _ _ _ _ => rfl⟩⟩
      · rw [zero]
        change s.mem.read64 _ = s.mem.read64 _ + 0#64
        rw [BitVec.add_zero]
      · intro i hi
        omega
    · have positive : 0 < remaining s := by
        by_contra h
        apply empty
        apply BitVec.eq_of_toNat_eq
        change remaining s = 0
        omega
      obtain ⟨mid,dt,ct,path⟩ := linked_block (fpcr := fpcr) reloc body pc empty
      have first := block_effect body path
      have next := next_body body first
      have smaller : remaining mid < n := by
        rw [first.remaining,← lengthEq]
        exact Reference.chunk_decreases _ positive
      obtain ⟨out,rest,done⟩ := ih _ smaller mid next first.pc rfl
      have sameScratch : scratch mid = scratch s := by simp only [scratch,first.stack]
      have sameAddr : counterAddress mid = counterAddress s := by simp only [counterAddress,first.root]
      have sameCounter : counterRegion mid = counterRegion s := by simp only [counterRegion,sameAddr]
      have tail := (output_tail body.outputValid first).2
      refine ⟨out,.more empty path rest,⟨done.pc,done.live,done.stack.trans first.stack,
        done.root.trans first.root,done.x18.trans first.x18,done.stable.trans first.stable,?_,?_,?_⟩⟩
      · have conclusion := done.counter
        rw [sameAddr,first.counter,first.remaining] at conclusion
        exact conclusion.trans (Reference.finalCounter_step _ _ positive).symm
      · intro i inside
        by_cases head : i < min (remaining s) 32
        · let p := (output s).base + BitVec.ofNat 64 i
          have belongs := caller_region_contains_offset (output s) body.outputValid i inside
          have outside : ¬ (output mid).Contains p := chunk_before_tail first body.outputValid i head
          have awayFrame : ¬ (scratch mid).Contains p := by
            rw [sameScratch]
            exact fun h => body.outputScratch _ ⟨belongs,h⟩
          have awayCounter : ¬ (counterRegion mid).Contains p := by
            rw [sameCounter]
            exact fun h => body.outputCounter _ ⟨belongs,h⟩
          have cells := done.untouched p awayFrame awayCounter outside
          have byteEq : out.mem.read8 p = mid.mem.read8 p := by unfold Memory.read8; rw [cells]
          exact byteEq.trans (first.copied i head)
        · have full : min (remaining s) 32 = 32 := Nat.min_eq_right (by omega)
          have index : i = 32 + (i - 32) := by omega
          have tailBound : i - 32 < remaining mid := by rw [first.remaining,full]; omega
          have tailByte := done.outputBytes (i - 32) tailBound
          have addr : (output mid).base = (output s).base + 32#64 := by
            change mid.readReg64 .x20 = _
            rw [first.destination,full]
            rfl
          rw [addr,BitVec.add_assoc,← (show BitVec.ofNat 64 32 = 32#64 from rfl),← BitVec.ofNat_add,
            ← index,first.key,sameAddr,first.counter] at tailByte
          have ref := Reference.outputByte_tail (keyBytes s) (s.mem.read64 (counterAddress s)) (i - 32)
          rw [← index] at ref
          exact tailByte.trans (congrArg UInt8.toBitVec ref.symm)
      · intro p outsideScratch outsideCounter outsideOutput
        have k : ¬ (scratch mid).Contains p := sameScratch.symm ▸ outsideScratch
        have c : ¬ (counterRegion mid).Contains p := sameCounter.symm ▸ outsideCounter
        have d : ¬ (output mid).Contains p := fun h => outsideOutput (tail p h)
        exact (done.untouched p k c d).trans
          (first.untouched p outsideScratch outsideCounter (fun h => outsideOutput (chunk_output_sub h)))

end Discv5.Random.ARM64
