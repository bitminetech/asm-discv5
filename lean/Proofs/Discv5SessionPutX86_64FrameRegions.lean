import Proofs.Discv5SessionPutX86_64SlotEffect
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000

theorem frame_regions_from_bounds (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat)
    (slotValid : (outputSlot s).Valid) : FrameRegions s := by
  have baseNat : (s.regs.rsp - 128#64).toNat = s.regs.rsp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by change 128 ≤ s.regs.rsp.toNat; omega)]
    rfl
  have findBase : (findInput s).regs.rsp - 64#64 = s.regs.rsp - 128#64 := by
    rw [(find_input_registers s).1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (s.regs.rsp + ·) (by decide)
  have slotBase : (selectedAddress s + 32#64).toNat = (selectedAddress s).toNat + 32 := by
    rw [BitVec.toNat_add_of_lt]
    · rfl
    · change (selectedAddress s).toNat + 32 < 2^64
      change (selectedAddress s).toNat + 112 ≤ 2^64 at slotValid
      omega
  have stackByte (k j : Nat) (hk : k < 8) (hj : j < 8) :
      (privateStack s).Contains (spillAddress s (k + 1) + BitVec.ofNat 64 j) := by
    have pos := spill_nat s (by omega) (n := k + 1) (by omega)
    have lim := s.regs.rsp.isLt
    change (s.regs.rsp - 128#64).toNat ≤
      (spillAddress s (k + 1) + BitVec.ofNat 64 j).toNat ∧
      (spillAddress s (k + 1) + BitVec.ofNat 64 j).toNat <
        (s.regs.rsp - 128#64).toNat + 128
    rw [baseNat, BitVec.toNat_add, BitVec.toNat_ofNat, pos,
      Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * (k + 1) + j < 2^64 by omega)]
    omega
  constructor
  · intro q outside inside
    apply outside
    change (s.regs.rsp - 128#64).toNat ≤ q.toNat ∧ q.toNat < (s.regs.rsp - 128#64).toNat + 128
    change ((findInput s).regs.rsp - 64#64).toNat ≤ q.toNat ∧
      q.toNat < ((findInput s).regs.rsp - 64#64).toNat + 64 at inside
    rw [findBase] at inside
    omega
  · intro q outside k hk j hj same
    apply outside
    rw [same]
    exact stackByte k j hk hj
  · intro q outside j hj same
    have same' : q = spillAddress s 8 + BitVec.ofNat 64 j := by
      have sp := (find_input_registers s).1
      simpa [spillAddress, sp] using same
    exact outside (by rw [same']; exact stackByte 7 j (by decide) hj)
  · intro q outside inside
    apply outside
    change (selectedAddress s).toNat ≤ q.toNat ∧ q.toNat < (selectedAddress s).toNat + 112
    change (selectedAddress s).toNat ≤ q.toNat ∧ q.toNat < (selectedAddress s).toNat + 32 at inside
    omega
  · intro q outside inside
    apply outside
    change (selectedAddress s).toNat ≤ q.toNat ∧ q.toNat < (selectedAddress s).toNat + 112
    change (selectedAddress s + 32#64).toNat ≤ q.toNat ∧ q.toNat < (selectedAddress s + 32#64).toNat + 32 at inside
    rw [slotBase] at inside
    omega
  · intro q outside off member j hj same
    apply outside
    rw [same]
    have member' : off = 64#64 ∨ off = 72#64 ∨ off = 80#64 ∨ off = 88#64 ∨ off = 96#64 ∨ off = 104#64 := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using member
    rcases member' with rfl | rfl | rfl | rfl | rfl | rfl
    · have hit := Discv5.Bucket.X86_64.offset_in slotValid (i := 64 + j) (by change 64 + j < 112; omega)
      simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using hit
    · have hit := Discv5.Bucket.X86_64.offset_in slotValid (i := 72 + j) (by change 72 + j < 112; omega)
      simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using hit
    · have hit := Discv5.Bucket.X86_64.offset_in slotValid (i := 80 + j) (by change 80 + j < 112; omega)
      simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using hit
    · have hit := Discv5.Bucket.X86_64.offset_in slotValid (i := 88 + j) (by change 88 + j < 112; omega)
      simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using hit
    · have hit := Discv5.Bucket.X86_64.offset_in slotValid (i := 96 + j) (by change 96 + j < 112; omega)
      simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using hit
    · have hit := Discv5.Bucket.X86_64.offset_in slotValid (i := 104 + j) (by change 104 + j < 112; omega)
      simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using hit


theorem copy_sources_from_bounds (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat)
    (slotValid : (outputSlot s).Valid)
    (stackOutput : (privateStack s).Disjoint (outputSlot s))
    (idStack : ∀ i < 32, ¬(privateStack s).Contains (s.regs.rsi + BitVec.ofNat 64 i))
    (endpointStack : ∀ i < 32, ¬(privateStack s).Contains (s.regs.rdx + BitVec.ofNat 64 i))
    (endpointSlot : ∀ i < 32, ¬(outputSlot s).Contains (s.regs.rdx + BitVec.ofNat 64 i)) :
    CopySources s := by
  have regions := frame_regions_from_bounds s lower slotValid
  have baseBound : (selectedAddress s).toNat + 112 ≤ 2^64 := slotValid
  have secondNat : (selectedAddress s + 32#64).toNat = (selectedAddress s).toNat + 32 := by
    rw [BitVec.toNat_add_of_lt]
    · rfl
    · change (selectedAddress s).toNat + 32 < 2^64
      omega
  constructor
  · intro i hi
    exact ⟨regions.spills _ (idStack i hi), regions.findStack _ (idStack i hi)⟩
  · intro i hi
    exact ⟨regions.spills _ (endpointStack i hi), regions.findStack _ (endpointStack i hi)⟩
  · intro i hi
    exact regions.first _ (endpointSlot i hi)
  · intro i hi inside
    change (selectedAddress s + 32#64).toNat ≤ (selectedAddress s + BitVec.ofNat 64 i).toNat ∧
      (selectedAddress s + BitVec.ofNat 64 i).toNat < (selectedAddress s + 32#64).toNat + 32 at inside
    rw [secondNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (selectedAddress s).toNat + i < 2^64 by omega)] at inside
    omega
  · intro i hi
    have output : (outputSlot s).Contains (selectedAddress s + BitVec.ofNat 64 i) :=
      Discv5.Bucket.X86_64.offset_in slotValid (by change i < 112; omega)
    have notStack : ¬(privateStack s).Contains (selectedAddress s + BitVec.ofNat 64 i) := by
      intro h
      exact stackOutput _ h output
    exact regions.call _ notStack


theorem clock_source_from_regions (s : Cpu) (regions : FrameRegions s)
    (stack : ∀ i < 8, ¬(privateStack s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i))
    (slot : ∀ i < 8, ¬(outputSlot s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)) :
    ClockSource s := by
  constructor
  · intro i hi
    exact ⟨regions.spills _ (stack i hi), regions.findStack _ (stack i hi)⟩
  · intro i hi
    exact regions.first _ (slot i hi)
  · intro i hi
    exact regions.second _ (slot i hi)

theorem key_sources_from_regions (s : Cpu) (regions : FrameRegions s)
    (stack : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
      ∀ i < 8, ¬(privateStack s).Contains (src + BitVec.ofNat 64 i))
    (slot : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
      ∀ i < 8, ¬(outputSlot s).Contains (src + BitVec.ofNat 64 i)) :
    KeySources s := by
  constructor
  · intro src member i hi
    exact ⟨regions.spills _ (stack src member i hi), regions.findStack _ (stack src member i hi)⟩
  · intro src member i hi
    exact regions.first _ (slot src member i hi)
  · intro src member i hi
    exact regions.second _ (slot src member i hi)

end Discv5.SessionPut.X86_64
