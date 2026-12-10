import Proofs.Discv5SessionPutX86_64PublicSelection
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

/-- Original input regions may overlap one another. The exclusive slot and
private stack are separated from every input that must remain stable. -/
structure CallerRegions (s : Cpu) : Prop where
  stackOutput : (privateStack s).Disjoint (outputSlot s)
  idStack : ∀ i < 32, ¬(privateStack s).Contains (s.regs.rsi + BitVec.ofNat 64 i)
  endpointStack : ∀ i < 32, ¬(privateStack s).Contains (s.regs.rdx + BitVec.ofNat 64 i)
  endpointSlot : ∀ i < 32, ¬(outputSlot s).Contains (s.regs.rdx + BitVec.ofNat 64 i)
  clockStack : ∀ i < 8, ¬(privateStack s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)
  clockSlot : ∀ i < 8, ¬(outputSlot s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)
  keyStack : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, ¬(privateStack s).Contains (src + BitVec.ofNat 64 i)
  keySlot : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, ¬(outputSlot s).Contains (src + BitVec.ofNat 64 i)


theorem tail_byte_in_output (s : Cpu) (valid : (outputSlot s).Valid) (off : Address)
    (member : off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64]) (j : Nat) (hj : j < 8) :
    (outputSlot s).Contains (selectedAddress s + off + BitVec.ofNat 64 j) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := Discv5.Bucket.X86_64.offset_in valid (i := 64 + j) (by change 64 + j < 112; omega)
    simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using h
  · have h := Discv5.Bucket.X86_64.offset_in valid (i := 72 + j) (by change 72 + j < 112; omega)
    simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using h
  · have h := Discv5.Bucket.X86_64.offset_in valid (i := 80 + j) (by change 80 + j < 112; omega)
    simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using h
  · have h := Discv5.Bucket.X86_64.offset_in valid (i := 88 + j) (by change 88 + j < 112; omega)
    simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using h
  · have h := Discv5.Bucket.X86_64.offset_in valid (i := 96 + j) (by change 96 + j < 112; omega)
    simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using h
  · have h := Discv5.Bucket.X86_64.offset_in valid (i := 104 + j) (by change 104 + j < 112; omega)
    simpa [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using h

theorem payload_policy_from_regions {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (termination : TerminationPolicy authority g1 g2 stop s) (caller : CallerRegions s) :
    PayloadPolicy authority g1 g2 stop s := by
  refine ⟨termination, ?_⟩
  have valid := (selected_address_bounds s termination.stage.tableNonzero termination.stage.tableValid).2
  intro src member i hi off offMember j hj same
  have offMember' : off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at offMember ⊢
    rcases offMember with h | h | h | h | h <;> simp [h]
  have inside := tail_byte_in_output s valid off offMember' j hj
  have outside : ¬(outputSlot s).Contains (src + BitVec.ofNat 64 i) := by
    simp only [OriginalTailSources, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact caller.keySlot s.regs.rcx (by simp) i hi
    · exact caller.keySlot (s.regs.rcx + 8#64) (by simp) i hi
    · exact caller.keySlot s.regs.r8 (by simp) i hi
    · exact caller.keySlot (s.regs.r8 + 8#64) (by simp) i hi
    · exact caller.clockSlot i hi
  exact outside (by rw [same]; exact inside)

theorem entry_regions_progress {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (termination : TerminationPolicy authority g1 g2 stop s) (caller : CallerRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧ SlotEffect s t ∧ Frame s t ∧
      (∀ u partialEvents, Replay s.rip stop s partialEvents u →
        partialEvents.length ≤ events.length ∧
        ∃ suffix, events = partialEvents ++ suffix ∧ Replay s.rip stop u suffix t) := by
  have p := payload_policy_from_regions termination caller
  have valid := (selected_address_bounds s termination.stage.tableNonzero termination.stage.tableValid).2
  have regions := frame_regions_from_bounds s lower valid
  have source := copy_sources_from_bounds s lower valid caller.stackOutput caller.idStack caller.endpointStack caller.endpointSlot
  have clock := clock_source_from_regions s regions caller.clockStack caller.clockSlot
  have keys := key_sources_from_regions s regions caller.keyStack caller.keySlot
  exact entry_prefix_progress p source clock keys regions (by omega) upper

end Discv5.SessionPut.X86_64
