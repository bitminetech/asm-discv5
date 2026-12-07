import Proofs.Discv5ShellClockRISCV64LinuxTrace

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false

def spilled : Fin 7 → GPR
  | 0 => .ra | 1 => .s1 | 2 => .s2 | 3 => .s3 | 4 => .s4 | 5 => .s5 | 6 => .s6

def spillSlot (n : Nat) (fits : n ≤ 7) : Slot := ⟨n+1, by omega⟩
def reloadSlot (n : Nat) (fits : n ≤ 7) : Slot := ⟨n+22, by omega⟩
def spillOffset (i : Fin 7) : Nat := 8 * i.val

private theorem finCases (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  have within := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases h with v|v|v|v|v|v|v
  · exact Or.inl (Fin.ext v)
  · exact Or.inr (Or.inl (Fin.ext v))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext v)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v))))))

theorem spillShape (i : Fin 7) :
    (siteAt (spillSlot i.val (by omega))).scalar =
      .STORE (BitVec.ofNat 12 (spillOffset i), .Regidx (spilled i).number, .Regidx 2, 8) := by
  rcases finCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem reloadShape (i : Fin 7) :
    (siteAt (reloadSlot i.val (by omega))).scalar =
      .LOAD (BitVec.ofNat 12 (spillOffset i), .Regidx 2, .Regidx (spilled i).number, false, 8) := by
  rcases finCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem spillNext (base : Address) (i : Fin 7) :
    straight base (spillSlot i.val (by omega)) = sitePC base (spillSlot (i.val + 1) i.isLt) := by
  rcases finCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact straight_to _ _ _ rfl

theorem reloadNext (base : Address) (i : Fin 7) :
    straight base (reloadSlot i.val (by omega)) = sitePC base (reloadSlot (i.val + 1) i.isLt) := by
  rcases finCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact straight_to _ _ _ rfl

theorem spillImmediate (i : Fin 7) : (BitVec.ofNat 12 (spillOffset i)).signExtend 64 =
    BitVec.ofNat 64 (spillOffset i) := by
  rcases finCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def spillAddress (initial : Machine) (i : Fin 7) : Address :=
  (frame (sp initial)).base + BitVec.ofNat 64 (spillOffset i)

def Saved (p : Placement) (initial s : Machine) (rf : Registers) (count : Nat) : Prop :=
  ∀ i : Fin 7, i.val < count → mappedBytes (dataView p s) (spillAddress initial i) 8 = rf (spilled i)

theorem spillLoan {p : Placement} {initial : Machine} (e : Entry p initial) (i : Fin 7) :
    Span (frame (sp initial)) (spillAddress initial i) 8 ∧ (spillAddress initial i).toNat % 8 = 0 :=
  stackLoan e (spillOffset i) (by unfold spillOffset; omega) (by simp [spillOffset])

theorem saved_stable {p : Placement} {initial s t : Machine} (e : Entry p initial)
    {rf : Registers} {count : Nat} (saved : Saved p initial s rf count)
    (frameSame : ∀ v, (frame (sp initial)).Contains v → t.mem[(p.backing v).toNat]? = s.mem[(p.backing v).toNat]?) :
    Saved p initial t rf count := by
  intro i written
  apply mapped_word
  intro j fit
  have original := congrArg (BitVec.extractLsb' (8 * j) 8) (saved i written)
  have actual : (mappedBytes (dataView p s) (spillAddress initial i) 8).extractLsb' (8 * j) 8 =
      (dataView p s).byteAt (spillAddress initial i + BitVec.ofNat 64 j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit within
    simp only [BitVec.getLsbD_extractLsb', within, decide_true, Bool.true_and]
    exact wordBit _ _ _ _ _ fit within
  rw [actual] at original
  have same := frameSame _ ((spillLoan e i).1 j fit)
  change t.mem[(p.backing (spillAddress initial i + BitVec.ofNat 64 j)).toNat]?.getD 0 = _
  rw [same]
  exact original

theorem spill_other {p : Placement} {initial s : Machine} (e : Entry p initial)
    (i j : Fin 7) (different : i ≠ j) (value : Address) :
    mappedBytes (dataView p (writeRAM s (p.backing (spillAddress initial i)) 8 value))
      (spillAddress initial j) 8 = mappedBytes (dataView p s) (spillAddress initial j) 8 := by
  apply mapped_word
  intro k fit
  have actual : (mappedBytes (dataView p s) (spillAddress initial j) 8).extractLsb' (8 * k) 8 =
      (dataView p s).byteAt (spillAddress initial j + BitVec.ofNat 64 k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit within
    simp only [BitVec.getLsbD_extractLsb', within, decide_true, Bool.true_and]
    exact wordBit _ _ _ _ _ fit within
  rw [actual]
  unfold dataView
  simp only
  have place := spillLoan e i
  rw [writeOutside e _ (Or.inl place.1) place.2 value]
  intro l within
  apply e.boundary.dataDistinct _ _ (Or.inl (place.1 l within)) (Or.inl ((spillLoan e j).1 k fit))
  unfold spillAddress
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro equal
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (frame (sp initial)).base).mp equal)
  have h₁ : spillOffset i + l < 2^64 := by unfold spillOffset; omega
  have h₂ : spillOffset j + k < 2^64 := by unfold spillOffset; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, spillOffset] at offsets
  exact different (Fin.ext (by omega))

theorem spillEvent (base stack out : Address) (s : Machine) (i : Fin 7)
    (stackReg : GPR.stack.read s = some (frame stack).base) :
    .user (observed base (spillSlot i.val (by omega)) s) = publicEvent base stack out (spillSlot i.val (by omega)) := by
  have eq : sp s = (frame stack).base := by
    change s.regs.get? .x2 = _ at stackReg
    simp [sp, stackReg]
  simp only [publicEvent, observed, eq, observedFrom, spillShape]
  rfl

def prologueSpillTrace (initial : Machine) (n : Nat) (fits : n ≤ 7) : List Observation :=
  (List.finRange n).map (fun i => publicEvent (pc initial) (sp initial) (destination initial)
    (spillSlot i.val (by have := i.isLt; omega)))

theorem spill_one {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply) (i : Fin 7) (rf : Registers)
    (live : Cursor p initial (spillSlot i.val (by omega)) rf s)
    (stack : rf .stack = (frame (sp initial)).base)
    (saved : Saved p initial s rf i.val) :
    ∃ t, Cursor p initial (spillSlot (i.val + 1) i.isLt) rf t ∧
      Saved p initial t rf (i.val + 1) ∧ FramePreserved p initial s t ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s [publicEvent (pc initial) (sp initial) (destination initial) (spillSlot i.val (by omega))] t := by
  let idx := spillSlot i.val (by omega)
  let next := spillSlot (i.val + 1) i.isLt
  let imm := BitVec.ofNat 12 (spillOffset i)
  have address : (frame (sp initial)).base + imm.signExtend 64 = spillAddress initial i := by
    rw [show imm.signExtend 64 = BitVec.ofNat 64 (spillOffset i) from spillImmediate i]
    rfl
  have slotLoan := spillLoan e i
  have relevant : Span (frame (sp initial)) ((frame (sp initial)).base + imm.signExtend 64) 8 := by simpa only [address] using slotLoan.1
  have alignment : ((frame (sp initial)).base + imm.signExtend 64).toNat % 8 = 0 := by
    simpa only [address] using slotLoan.2
  have current := putNext_agrees live.known (straight (pc initial) idx)
  have normal : idx ≠ nestedSlot ∧ idx ≠ syscallSlot := by
    constructor <;> intro h <;> have := congrArg Fin.val h <;> simp [idx, spillSlot, nestedSlot, syscallSlot] at this <;> omega
  obtain ⟨stable, atPC, step⟩ := store_at e clock random idx next normal live.stable live.atPC
    (spillNext (pc initial) i) (spilled i) .stack (rf (spilled i)) (frame (sp initial)).base imm
    (spillShape i) (current (spilled i)) (stack ▸ current .stack) (Or.inl relevant) alignment
  have nativeStack : GPR.stack.read s = some (frame (sp initial)).base := stack ▸ live.known .stack
  have eq := spillEvent (pc initial) (sp initial) (destination initial) s i nativeStack
  refine ⟨_, ⟨stable, putPC_agrees current _, atPC⟩, ?_, ?_, ?_⟩
  case refine_3 => simpa only [idx, eq] using step
  · intro j found
    change mappedBytes (dataView p (writeRAM s (p.backing ((frame (sp initial)).base + imm.signExtend 64))
      8 (rf (spilled i)))) (spillAddress initial j) 8 = rf (spilled j)
    rw [address]
    by_cases same : i = j
    · cases same
      exact storedWord e _ _ (Or.inl slotLoan.1) slotLoan.2
    · rw [spill_other e i j same]
      exact saved j (by have := fun eq : i.val = j.val => same (Fin.ext eq); omega)
  · intro a outside
    exact writeOutside e _ (Or.inl relevant) alignment _ a
      (fun j fits alias => outside ⟨_, Or.inl (relevant j fits), alias⟩)

theorem initial_spills {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply) (rf : Registers)
    (live : Cursor p initial (spillSlot 0 (by decide)) rf s)
    (stack : rf .stack = (frame (sp initial)).base) :
    ∀ (n : Nat) (fits : n ≤ 7), ∃ t, Cursor p initial (spillSlot n fits) rf t ∧
      Saved p initial t rf n ∧ FramePreserved p initial s t ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s (prologueSpillTrace initial n fits) t := by
  intro n fits
  induction n with
  | zero => exact ⟨s, live, fun _ bad => by omega, fun _ _ => rfl, .done _⟩
  | succ n ih =>
    obtain ⟨mid, prior, saved, frameSame, run⟩ := ih (by omega)
    obtain ⟨last, cursor, saved', frameSame', tail⟩ := spill_one e clock random ⟨n, fits⟩ rf prior stack saved
    refine ⟨last, cursor, saved', fun a out => (frameSame' a out).trans (frameSame a out), ?_⟩
    simpa only [prologueSpillTrace, List.finRange_succ_last, List.map_append, List.map_map,
      List.map_singleton, Function.comp_def, Fin.val_castSucc, Fin.val_last] using run.append tail

end Discv5.ShellClock.RISCV64.Linux
