import Proofs.Discv5ShellReceiveARM64LinuxPadding

namespace Discv5.ShellReceive.ARM64.Linux
open Arm64 Discv5.Baseline

def padExit (s t : State) : State := (padCompared t).setPC (pcAt s.pc 81)

def padAddress (s : State) (off : Nat) : Address :=
  (eventStorage s).base + BitVec.ofNat 64 off

theorem pad_address_nat {table socket deadline s} (e : Entry table socket deadline s)
    {off : Nat} (fits : off ≤ eventCapacity) :
    (padAddress s off).toNat = (eventStorage s).base.toNat + off := by
  have bound := e.eventEnd
  have small : off < 2^64 := by unfold eventCapacity at fits; omega
  simp only [padAddress, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  apply Nat.mod_eq_of_lt
  omega

theorem pad_address_succ (s : State) (off : Nat) :
    padAddress s off + 1 = padAddress s (off + 1) := by
  unfold padAddress
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  rfl

def padMemory (s : State) (mem : Memory) (off : Nat) : Nat → Memory
  | 0 => mem
  | work + 1 => padMemory s (mem.write8 (padAddress s off) 0#8) (off + 1) work

theorem pad_run {table socket deadline s} (e : Entry table socket deadline s)
    (work : Nat) :
    ∀ (t : State) (off : Nat), off + work ≤ eventCapacity →
      Frame s t → t.status = .Running → t.pc = pcAt s.pc 71 →
      t.readReg64 (.gpr 10) = padAddress s off →
      t.readReg64 (.gpr 11) = padAddress s (off + work) →
      ∃ trace u, Replay s t trace [] u ∧
        trace.length = 4 * work + 2 ∧ Frame s u ∧
        u.status = .Running ∧ u.pc = pcAt s.pc 81 ∧ u.sp = t.sp ∧
        u.mem = padMemory s t.mem off work := by
  induction work with
  | zero =>
    intro t off _ stable running position first last
    have done : (t.readReg64 (.gpr 11)).toNat ≤ (t.readReg64 (.gpr 10)).toNat := by
      rw [first, last, Nat.add_zero]
      exact Nat.le_refl _
    obtain ⟨trace, steps, len⟩ := pad_test e stable running position
    simp only [done, if_true] at steps
    exact ⟨trace, padExit s t, steps, len, stable, running, rfl, rfl, rfl⟩
  | succ work ih =>
    intro t off fits stable running position first last
    have pending : ¬ (t.readReg64 (.gpr 11)).toNat ≤ (t.readReg64 (.gpr 10)).toNat := by
      rw [first, last, pad_address_nat e fits, pad_address_nat e (by omega)]
      omega
    obtain ⟨trace, test, testLen⟩ := pad_test e stable running position
    simp only [pending, if_false] at test
    let next := (padCompared t).setPC (pcAt s.pc 73)
    change Replay s t trace [] next at test
    have nextFirst : next.readReg64 (.gpr 10) = padAddress s off := first
    obtain ⟨writes, step, writeLen, after⟩ := pad_store e (t := next) stable running rfl off (by omega) nextFirst
    have advanced : (padLoop s next).readReg64 (.gpr 10) = padAddress s (off + 1) := by
      change next.readReg64 (.gpr 10) + 1 = _
      rw [nextFirst, pad_address_succ]
    have last' : (padLoop s next).readReg64 (.gpr 11) = padAddress s (off + 1 + work) := by
      change t.readReg64 (.gpr 11) = _
      rw [last, show off + (work + 1) = off + 1 + work by omega]
    obtain ⟨rest, u, tail, tailLen, finalFrame, finalRunning, finalPC, finalSP, finalMem⟩ :=
      ih (padLoop s next) (off + 1) (by omega) after running rfl advanced last'
    refine ⟨_, u, (test.append step).append tail, ?_, finalFrame, finalRunning, finalPC, finalSP, ?_⟩
    · simp only [List.length_append, testLen, writeLen, tailLen]
      omega
    · rw [finalMem]
      change padMemory s (t.mem.write8 (next.readReg64 (.gpr 10)) 0#8) (off + 1) work = _
      rw [nextFirst]
      rfl

theorem pad_memory_outside (s : State) (mem : Memory) (off work : Nat) (a : Address)
    (outside : ∀ i < work, a ≠ padAddress s (off + i)) :
    (padMemory s mem off work).cells a = mem.cells a := by
  induction work generalizing off mem with
  | zero => rfl
  | succ work ih =>
    rw [padMemory, ih]
    · have notHere := outside 0 (by omega)
      rw [Nat.add_zero] at notHere
      simp [Memory.write8, notHere]
    · intro i inside
      rw [show off + 1 + i = off + (i + 1) by omega]
      exact outside (i + 1) (by omega)

theorem pad_memory_saved {table socket deadline s t u} (e : Entry table socket deadline s)
    (before : Saved s t) (off work : Nat) (fits : off + work ≤ eventCapacity)
    (after : u.mem = padMemory s t.mem off work) :
    Saved s u := by
  apply saved_event e before
  intro a outside
  rw [after]
  apply pad_memory_outside
  intro i inside same
  apply outside
  rw [same]
  have region := e.regions (eventStorage s) (by simp [writableRegions])
  have part : off + i + 1 ≤ (eventStorage s).size := by
    change off + i + 1 ≤ eventCapacity
    omega
  have member := offset_span region (off := off + i) (width := 1) part 0 (by decide)
  simpa [padAddress] using member

theorem pad_memory_zero {table socket deadline s} (e : Entry table socket deadline s)
    (mem : Memory) (off work : Nat) (fits : off + work ≤ eventCapacity)
    (i : Nat) (inside : i < work) :
    (padMemory s mem off work).read8 (padAddress s (off + i)) = 0 := by
  induction work generalizing off mem i with
  | zero => omega
  | succ work ih =>
    rw [padMemory]
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      have preserve := pad_memory_outside s (mem.write8 (padAddress s off) 0#8)
        (off + 1) work (padAddress s off) (by
          intro j fit same
          have vals := congrArg BitVec.toNat same
          rw [pad_address_nat e (by omega), pad_address_nat e (by omega)] at vals
          omega)
      unfold Memory.read8
      rw [preserve]
      simp [Memory.write8]
    | succ i =>
      rw [show off + (i + 1) = off + 1 + i by omega]
      exact ih _ _ (by omega) _ (by omega)

end Discv5.ShellReceive.ARM64.Linux
