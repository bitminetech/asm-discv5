import Proofs.Discv5ChallengeFindX86_64
import Proofs.Discv5BucketX86_64Prologue
import Proofs.Discv5BucketX86_64Saved

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills spill_one_less writeN_outside
  offset_in read_write_word read_word_unchanged push_effect)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]!}

theorem slot_inside {a : Authority} {s : Cpu} (entry : Entry a s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 10) (byte : j < 8) :
    (stack s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have enough := entry.stackLower
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]
  have baseNat : (stack s).base.toNat = s.regs.rsp.toNat - 80 := by
    exact BitVec.toNat_sub_of_le enough
  change (stack s).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 80
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spills_outside {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6)
    {p : Address} (outside : ¬(stack s).Contains p) : (spills s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ slot_inside entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 10) hj)

def Written (s : Cpu) (p : Address) : Prop :=
  (stack s).Contains p ∨ ∃ i < slotCount, (sentLoan s i).Contains p

def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ p, ¬Written s p → m.read p = s.mem.read p

theorem Frame.caller {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    ImageLoaded s.rip m := by
  change memoryImage s.rip m = Image.x86_64
  refine Eq.trans ?_ entry.callerImage
  unfold memoryImage
  apply List.map_congr_left
  intro i listed
  rw [frame]
  have inside := offset_in entry.callerCodeValid (List.mem_range.mp listed)
  rintro (inStack | ⟨j, hi, sent⟩)
  · exact (entry.stackSeparate _ inStack).1 inside
  · exact (entry.sentSeparate j hi _ sent).1 inside

theorem Frame.callee {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    Discv5.Model.ByteEqual.X86_64.ImageLoaded (target s.rip) m := by
  let codeSize := (calleeCode s).size
  intro i
  refine Eq.trans ?_ (entry.calleeImage i)
  unfold Discv5.Model.ByteEqual.X86_64.codeBytes
  apply List.map_congr_left
  intro k member
  rw [frame]
  have bounds : ∀ i : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[i.val]! +
      Discv5.Model.ByteEqual.X86_64.instructions[i.val]!.len ≤
        Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  have inside := List.mem_range.mp member
  have code : (calleeCode s).Contains
      (Discv5.Model.ByteEqual.X86_64.sitePC (target s.rip) i + BitVec.ofNat 64 k) := by
    unfold Discv5.Model.ByteEqual.X86_64.sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.calleeCodeValid (by
      change Discv5.Model.ByteEqual.X86_64.offsets[i.val]! + k < _
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) (bounds i))
  rintro (inStack | ⟨j, hi, sent⟩)
  · exact (entry.stackSeparate _ inStack).2.1 code
  · exact (entry.sentSeparate j hi _ sent).2.1 code

theorem afterPush_image {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6) :
    ImageLoaded s.rip (afterPush s n).mem :=
  Frame.caller entry (fun _ outside => spills_outside entry n fit (fun stack => outside (.inl stack)))

def prologueEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8)⟩

def prologueTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => prologueTrace s n ++ [prologueEvent s n]

private theorem prologue_inst (n : Nat) (fit : n < 6) :
    instructions[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem push_step {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by omega⟩
  have live : (afterPush s n).ms = none := entry.running
  obtain ⟨instruction, offset⟩ := prologue_inst n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step instructions[i.val]! (afterPush s n) = afterPush s (n + 1) := by
    change step instructions[n]! _ = _
    rw [instruction, push_effect _ _ _ live, readReg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        s.rip + BitVec.ofNat 64 offsets[n + 1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have fetched := retireAt entry i (afterPush_image entry n (by omega)) live rfl (show
    step (instructionAt i) (afterPush s n) = afterPush s (n + 1) from executed)
  change Replay s.rip (continuation s) (afterPush s n)
    [observe (afterPush s n) instructions[n]!] (afterPush s (n + 1)) at fetched
  rw [instruction] at fetched
  change Replay s.rip (continuation s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8)⟩] (afterPush s (n + 1)) at fetched
  rwa [spill_one_less] at fetched

theorem pushes {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (continuation s) s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (push_step entry n (by omega))

theorem slot_nat {a : Authority} {s : Cpu} (entry : Entry a s) {n : Nat} (bound : n ≤ 10) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackLower
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slots_separate {a : Authority} {s : Cpu} (entry : Entry a s) {i k : Nat}
    (one : 0 < i) (two : 0 < k) (first : i ≤ 10) (second : k ≤ 10) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq equal
  have h := congrArg BitVec.toNat equal
  have natI := slot_nat entry first
  have natK := slot_nat entry second
  have stackFits := s.regs.rsp.isLt
  have stackLower := entry.stackLower
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natI, natK, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

theorem read_other_slot {a : Authority} {s : Cpu} (entry : Entry a s) (memory : Mem)
    (value : Val) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 10) (second : k ≤ 10) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside memory _ _ value 8 (slots_separate entry one two first second distinct j hj)

theorem saved_word {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_slot entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

structure StackFrame (s : Cpu) (m : Mem) : Prop where
  outside : Frame s m
  saved : ∀ i < 6, m.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i)

theorem StackFrame.initial {a : Authority} {s : Cpu} (entry : Entry a s) : StackFrame s (spills s 6) :=
  ⟨fun _ outside => spills_outside entry 6 (by decide) (fun stack => outside (.inl stack)), fun i hi => saved_word entry 6 (by decide) hi⟩

theorem StackFrame.store {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s)
    (frame : StackFrame s m) {n : Nat} (lo : 6 < n) (hi : n ≤ 10) (value : Address) :
    StackFrame s (m.writeSize .q (spillAddress s n) value) := by
  refine ⟨?_, ?_⟩
  · intro p outside
    unfold Mem.writeSize
    rw [writeN_outside, frame.outside p outside]
    intro j hj eq
    exact outside (.inl (eq ▸ slot_inside entry (by omega : 0 < n) hi hj))
  · intro i saved
    rw [read_other_slot entry m value (by omega) (by omega) (by omega) hi (by omega)]
    exact frame.saved i saved

end Discv5.ChallengeFind.X86_64
