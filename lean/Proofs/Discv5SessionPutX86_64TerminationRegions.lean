import Proofs.Discv5SessionPutX86_64PublicReturn
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

def wholeStack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 136⟩
def ownCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩

theorem whole_stack_valid (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat)
    (upper : s.regs.rsp.toNat + 8 ≤ 2^64) : (wholeStack s).Valid := by
  change (s.regs.rsp - 128#64).toNat + 136 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (by change 128 ≤ s.regs.rsp.toNat; omega)]
  change s.regs.rsp.toNat - 128 + 136 ≤ 2^64
  omega

theorem tail_stack_address (s : Cpu) (k : Nat) :
    tailSP s + BitVec.ofNat 64 k = (s.regs.rsp - 128#64) + BitVec.ofNat 64 (72 + k) := by
  have sp := (find_input_registers s).1
  simp only [tailSP, sp, BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc s.regs.rsp (-64#64) 8#64, ← BitVec.add_assoc (s.regs.rsp + -128#64)]
  rw [BitVec.add_assoc s.regs.rsp (-128#64) (BitVec.ofNat 64 72)]
  have offsets : -64#64 + 8#64 = -128#64 + BitVec.ofNat 64 72 := by decide
  rw [offsets]

theorem tail_stack_in_whole (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat)
    (upper : s.regs.rsp.toNat + 8 ≤ 2^64) (k : Nat) (hk : k < 64) :
    (wholeStack s).Contains (tailSP s + BitVec.ofNat 64 k) := by
  rw [tail_stack_address]
  exact Discv5.Bucket.X86_64.offset_in (whole_stack_valid s lower upper) (by change 72 + k < 136; omega)

theorem tail_stack_nat (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat)
    (upper : s.regs.rsp.toNat + 8 ≤ 2^64) (k : Nat) (hk : k < 64) :
    (tailSP s + BitVec.ofNat 64 k).toNat = s.regs.rsp.toNat - 56 + k := by
  rw [tail_stack_address, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_sub_of_le (by change 128 ≤ s.regs.rsp.toNat; omega)]
  change (s.regs.rsp.toNat - 128 + (72 + k) % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (show 72 + k < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 128 + (72 + k) < 2^64 by omega)]
  omega


theorem private_stack_in_whole (s : Cpu) (q : Address)
    (inside : (privateStack s).Contains q) : (wholeStack s).Contains q := by
  change (s.regs.rsp - 128#64).toNat ≤ q.toNat ∧ q.toNat < (s.regs.rsp - 128#64).toNat + 136
  change (s.regs.rsp - 128#64).toNat ≤ q.toNat ∧ q.toNat < (s.regs.rsp - 128#64).toNat + 128 at inside
  omega

theorem private_output_separate (s : Cpu) (separate : (wholeStack s).Disjoint (outputSlot s)) :
    (privateStack s).Disjoint (outputSlot s) := by
  intro q inside
  exact separate q (private_stack_in_whole s q inside)

theorem termination_from_regions {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (stage : StagePolicy authority g1 g2 stop s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (codeValid : (ownCode s).Valid)
    (codeOutput : (ownCode s).Disjoint (outputSlot s))
    (stackOutput : (wholeStack s).Disjoint (outputSlot s))
    (retCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (retStop : s.mem.readSize .q s.regs.rsp = stop) :
    TerminationPolicy authority g1 g2 stop s := by
  have slotValid := (selected_address_bounds s stage.tableNonzero stage.tableValid).2
  have regions := frame_regions_from_bounds s lower slotValid
  have findBase : (findInput s).regs.rsp - 64#64 = s.regs.rsp - 128#64 := by
    rw [(find_input_registers s).1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (s.regs.rsp + ·) (by decide)
  have findBaseNat : ((findInput s).regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 128 := by
    rw [findBase, BitVec.toNat_sub_of_le (by change 128 ≤ s.regs.rsp.toNat; omega)]
    rfl
  have callNat : (findInput s).regs.rsp.toNat = s.regs.rsp.toNat - 64 := by
    rw [(find_input_registers s).1, BitVec.toNat_sub_of_le (by change 64 ≤ s.regs.rsp.toNat; omega)]
    rfl
  have callByteNat (j : Nat) (hj : j < 8) :
      ((findInput s).regs.rsp + BitVec.ofNat 64 j).toNat = s.regs.rsp.toNat - 64 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, callNat,
      Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 64 + j < 2^64 by have := s.regs.rsp.isLt; omega)]
  have stackOutside (k : Nat) (hk : k < 64) :
      ¬(outputSlot s).Contains (tailSP s + BitVec.ofNat 64 k) := by
    exact stackOutput _ (tail_stack_in_whole s lower upper k hk)
  have returnWord : (findInput s).mem.readSize .q (tailSP s + 56#64) = s.mem.readSize .q s.regs.rsp := by
    rw [tail_return_address]
    exact original_return_word s (return_spill_separate s (by omega) upper)
  refine ⟨stage, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off member n hn j hj equal
    have inCode : (ownCode s).Contains (s.rip + BitVec.ofNat 64 n) :=
      Discv5.Bucket.X86_64.offset_in codeValid hn
    have inOut := tail_byte_in_output s slotValid off member j hj
    exact codeOutput _ inCode (by rw [equal]; exact inOut)
  · intro k hk off member j hj equal
    have inStack := tail_stack_in_whole s lower upper k hk
    have inOut := tail_byte_in_output s slotValid off member j hj
    exact stackOutput _ inStack (by rw [equal]; exact inOut)
  · intro k hk inside
    change ((findInput s).regs.rsp - 64#64).toNat ≤ (tailSP s + BitVec.ofNat 64 k).toNat ∧
      (tailSP s + BitVec.ofNat 64 k).toNat < ((findInput s).regs.rsp - 64#64).toNat + 64 at inside
    rw [findBaseNat, tail_stack_nat s lower upper k hk] at inside
    omega
  · intro k hk j hj equal
    have natEqual := congrArg BitVec.toNat equal
    rw [tail_stack_nat s lower upper k hk, callByteNat j hj] at natEqual
    omega
  · intro k hk
    exact regions.first _ (stackOutside k hk)
  · intro k hk
    exact regions.second _ (stackOutside k hk)
  · rw [returnWord]
    exact retCanonical
  · rw [returnWord]
    exact retStop


theorem entry_from_original_regions {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (stage : StagePolicy authority g1 g2 stop s) (caller : CallerRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (codeValid : (ownCode s).Valid)
    (codeOutput : (ownCode s).Disjoint (outputSlot s))
    (stackOutput : (wholeStack s).Disjoint (outputSlot s))
    (retCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (retStop : s.mem.readSize .q s.regs.rsp = stop) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧ SlotEffect s t ∧ Frame s t ∧
      (∀ u partialEvents, Replay s.rip stop s partialEvents u →
        partialEvents.length ≤ events.length ∧
        ∃ suffix, events = partialEvents ++ suffix ∧ Replay s.rip stop u suffix t) := by
  exact entry_regions_progress
    (termination_from_regions stage lower upper codeValid codeOutput stackOutput retCanonical retStop)
    caller lower upper

end Discv5.SessionPut.X86_64
