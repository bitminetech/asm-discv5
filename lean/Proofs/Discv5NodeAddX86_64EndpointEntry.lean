import Proofs.Discv5NodeAddX86_64Frame
import Proofs.Discv5ENREndpointX86_64Memory

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside offset_in)

theorem endpoint_mem_outside {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {p : Address} (outside : ¬(stack s).Contains p) :
    (endpointCallState s).mem.read p = s.mem.read p := by
  have stackpos : ∀ j < 8, (stack s).Contains ((s.regs.rsp - 96#64) + BitVec.ofNat 64 j) := by
    intro j hj
    have h := slot_inside entry (n := 12) (by omega) (by omega) hj
    simpa [spillAddress] using h
  change (((setup5 s).mem.writeSize .q ((setup5 s).regs.rsp - 8#64)
    (sitePC s.rip ⟨13, by decide⟩)).read p) = _
  rw [(setup_registers s).2.2.2.2.2]
  simp only [BitVec.sub_sub]
  change (((setup5 s).mem.writeN (s.regs.rsp - 96#64)
    (sitePC s.rip ⟨13, by decide⟩) 8).read p) = _
  rw [writeN_outside]
  · change (spills s 6).read p = _
    exact spills_outside entry 6 (by omega) outside
  · intro j hj eq
    exact outside (eq ▸ stackpos j hj)

theorem endpoint_loaded {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Discv5.ENREndpoint.X86_64.ImageLoaded (childPC s.rip .endpoint) (endpointCallState s).mem := by
  change Discv5.ENREndpoint.X86_64.memoryImage _ _ = _
  have loaded := entry.endpointImage
  change Discv5.ENREndpoint.X86_64.memoryImage _ _ = _ at loaded
  rw [← loaded]
  unfold Discv5.ENREndpoint.X86_64.memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [endpoint_mem_outside entry]
  intro inStack
  have member : childCode s .endpoint ∈ codeRegions s := by simp [codeRegions]
  have ne : childCode s .endpoint ≠ stack s := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.ENREndpoint.Image.x86_64.length = 192 at h
    simp [Discv5.ENREndpoint.Image.x86_64] at h
  exact entry.stackSeparate (childCode s .endpoint) (List.mem_append_right _ member) ne _ inStack
    (offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

def stackSlice (s : Cpu) (offset width : Nat) : Region :=
  ⟨s.regs.rsp - BitVec.ofNat 64 offset, width⟩

theorem stack_slice_nat {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {offset width : Nat} (offsetBound : offset ≤ 192) (widthBound : width ≤ offset) :
    (stackSlice s offset width).Valid ∧ ∀ p, (stackSlice s offset width).Contains p → (stack s).Contains p := by
  have x : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have point : (s.regs.rsp - BitVec.ofNat 64 offset).toNat = s.regs.rsp.toNat - offset := by
    rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 offset).toNat ≤ s.regs.rsp.toNat; rw [x]; have := entry.stackLower; omega), x]
  have base : (stack s).base.toNat = s.regs.rsp.toNat - 192 := by
    exact BitVec.toNat_sub_of_le entry.stackLower
  have top := s.regs.rsp.isLt
  constructor
  · change (s.regs.rsp - BitVec.ofNat 64 offset).toNat + width ≤ 2^64
    rw [point]
    have := entry.stackLower
    omega
  · intro p hp
    change (s.regs.rsp - BitVec.ofNat 64 offset).toNat ≤ p.toNat ∧
      p.toNat < (s.regs.rsp - BitVec.ofNat 64 offset).toNat + width at hp
    change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 192
    rw [point] at hp
    rw [base]
    have := entry.stackLower
    omega

theorem endpoint_regions (s : Cpu) :
    Discv5.ENREndpoint.X86_64.code (endpointCallState s) = childCode s .endpoint ∧
    Discv5.ENREndpoint.X86_64.input (endpointCallState s) = ⟨enrBase s + 80#64, 48⟩ ∧
    Discv5.ENREndpoint.X86_64.output (endpointCallState s) = stackSlice s 88 32 ∧
    Discv5.ENREndpoint.X86_64.stack (endpointCallState s) = stackSlice s 96 8 := by
  simp [Discv5.ENREndpoint.X86_64.code, Discv5.ENREndpoint.X86_64.input,
    Discv5.ENREndpoint.X86_64.output, Discv5.ENREndpoint.X86_64.stack,
    Discv5.ENREndpoint.X86_64.source, Discv5.ENREndpoint.X86_64.destination,
    endpoint_call_registers, childCode, childExtent, enrBase, stackSlice]

theorem endpoint_input_subset {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    ∀ p, (⟨enrBase s + 80#64, 48⟩ : Region).Contains p → (enrInput s).Contains p := by
  have member : enrInput s ∈ readRegions s := by simp [readRegions]
  have valid := entry.readValid _ member
  have shifted : (enrBase s + 80#64).toNat = (enrBase s).toNat + 80 := by
    rw [BitVec.toNat_add]
    change (enrBase s).toNat + 128 ≤ 2^64 at valid
    simp only [BitVec.toNat_ofNat]
    have bound : (enrBase s).toNat + 80 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 80 < 2^64), Nat.mod_eq_of_lt bound]
  intro p hp
  change (enrBase s + 80#64).toNat ≤ p.toNat ∧ p.toNat < (enrBase s + 80#64).toNat + 48 at hp
  change (enrBase s).toNat ≤ p.toNat ∧ p.toNat < (enrBase s).toNat + 128
  rw [shifted] at hp
  omega

theorem stack_slices_disjoint {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    (stackSlice s 96 8).Disjoint (stackSlice s 88 32) := by
  have lower := entry.stackLower
  have a : (s.regs.rsp - 96#64).toNat = s.regs.rsp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ s.regs.rsp.toNat; omega)]
    rfl
  have b : (s.regs.rsp - 88#64).toNat = s.regs.rsp.toNat - 88 := by
    rw [BitVec.toNat_sub_of_le (by change 88 ≤ s.regs.rsp.toNat; omega)]
    rfl
  intro p hp hq
  change (s.regs.rsp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 96#64).toNat + 8 at hp
  change (s.regs.rsp - 88#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 88#64).toNat + 32 at hq
  rw [a] at hp
  rw [b] at hq
  omega

theorem endpoint_return_outside {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    ¬(childCode s .endpoint).Contains (sitePC s.rip ⟨13, by decide⟩) := by
  have codeMember : callerCode s ∈ codeRegions s := by simp [codeRegions]
  have valid := entry.codeValid _ codeMember
  have hi : s.rip.toNat + 449 ≤ 2^64 := valid
  have low := entry.codeBelow
  have target : (childPC s.rip .endpoint).toNat = s.rip.toNat - 1840 := by
    change (s.rip - 1840#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 1840 ≤ s.rip.toNat; omega)]
    rfl
  have ret : (sitePC s.rip ⟨13, by decide⟩).toNat = s.rip.toNat + 34 := by
    change (s.rip + 34#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 34 < 2^64), Nat.mod_eq_of_lt (by omega : s.rip.toNat + 34 < 2^64)]
  intro hit
  change (childPC s.rip .endpoint).toNat ≤ _ ∧ _ < (childPC s.rip .endpoint).toNat + Discv5.ENREndpoint.Image.x86_64.length at hit
  rw [target, ret] at hit
  have len : Discv5.ENREndpoint.Image.x86_64.length < 1840 := by decide +kernel
  omega

theorem endpoint_alignment {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    (endpointCallState s).regs.rsp.toNat % 16 = 8 := by
  rw [(endpoint_call_registers s).2.2.1]
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ s.regs.rsp.toNat; have := entry.stackLower; omega)]
  have align := entry.stackAlign
  have lower := entry.stackLower
  change (s.regs.rsp.toNat - 96) % 16 = 8
  omega

def endpointGrants (g : Grants) : Discv5.ENREndpoint.X86_64.Grants :=
  ⟨g.exec, g.read, g.write⟩

theorem endpoint_entry {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Discv5.ENREndpoint.X86_64.Entry (endpointGrants g) (endpointCallState s) := by
  have reg := endpoint_regions s
  have codeMember : childCode s .endpoint ∈ codeRegions s := by simp [codeRegions]
  have callerMember : callerCode s ∈ codeRegions s := by simp [codeRegions]
  have inpMember : enrInput s ∈ readRegions s := by simp [readRegions]
  have stackRead : stack s ∈ readRegions s := by simp [readRegions]
  have stackWrite : stack s ∈ writeRegions s := by simp [writeRegions]
  have outputSlice := stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)
  have callSlice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have inpNe : enrInput s ≠ stack s := by
    intro eq
    have h := congrArg Region.size eq
    change 128 = 192 at h
    omega
  have codeNe : childCode s .endpoint ≠ stack s := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.ENREndpoint.Image.x86_64.length = 192 at h
    simp [Discv5.ENREndpoint.Image.x86_64] at h
  have retInside : (callerCode s).Contains (sitePC s.rip ⟨13, by decide⟩) := by
    have := offset_in (entry.codeValid _ callerMember) (show 34 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using this
  have retPermit := entry.codeGrant _ callerMember _ retInside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(endpoint_call_registers s).2.2.2]
    exact endpoint_loaded entry
  · change (setup5 s).ms = none
    exact (native_setup entry).2.live
  · rw [reg.1]
    exact entry.codeValid _ codeMember
  · change (⟨(endpointCallState s).regs.rdi,128⟩ : Region).Valid
    rw [(endpoint_call_registers s).1]
    exact entry.readValid _ inpMember
  · rw [reg.2.2.1]
    exact outputSlice.1
  · rw [reg.2.2.2]
    exact callSlice.1
  · rw [reg.2.1, reg.2.2.1]
    intro p inp out
    exact entry.stackSeparate (enrInput s) (List.mem_append_left _ inpMember) inpNe p (outputSlice.2 _ out) (endpoint_input_subset entry _ inp)
  · rw [reg.1, reg.2.2.1]
    intro p code out
    exact entry.stackSeparate (childCode s .endpoint) (List.mem_append_right _ codeMember) codeNe p (outputSlice.2 _ out) code
  · rw [reg.2.2.2, reg.2.2.1]
    exact stack_slices_disjoint entry
  · exact endpoint_alignment entry
  · rw [endpoint_call_return]
    exact retPermit.2
  · rw [endpoint_call_return]
    exact retPermit.1
  · rw [endpoint_call_return, reg.1]
    exact endpoint_return_outside entry
  · rw [reg.1]
    intro a inside
    have h := entry.codeGrant _ codeMember a inside
    exact ⟨h.2, h.1⟩
  · rw [reg.2.1]
    intro a inside
    have h := entry.readGrant _ inpMember a (endpoint_input_subset entry _ inside)
    exact ⟨h.2, h.1⟩
  · rw [reg.2.2.1]
    intro a inside
    have h := entry.writeGrant _ stackWrite a (outputSlice.2 _ inside)
    exact ⟨h.2, h.1⟩
  · rw [reg.2.2.2]
    intro a inside
    have h := entry.readGrant _ stackRead a (callSlice.2 _ inside)
    exact ⟨h.2, h.1⟩

theorem endpoint_input_byte {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {off n : Nat} (near : 80 ≤ off) (fits : off + n ≤ 128) (j : Nat) (inside : j < n) :
    (endpointCallState s).mem.read (enrBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      s.mem.read (enrBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have child := endpoint_entry entry
  have h := Discv5.ENREndpoint.X86_64.inputSpan child near fits j inside
  have source : Discv5.ENREndpoint.X86_64.source (endpointCallState s) = enrBase s :=
    (endpoint_call_registers s).1
  rw [source, (endpoint_regions s).2.1] at h
  have member : enrInput s ∈ readRegions s := by simp [readRegions]
  have ne : enrInput s ≠ stack s := by
    intro eq
    have v := congrArg Region.size eq
    change 128 = 192 at v
    omega
  apply endpoint_mem_outside entry
  intro stackHit
  exact entry.stackSeparate (enrInput s) (List.mem_append_left _ member) ne _ stackHit (endpoint_input_subset entry _ h)

theorem endpoint_input_read {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (off n : Nat) (near : 80 ≤ off) (fits : off + n ≤ 128) :
    (endpointCallState s).mem.readN (enrBase s + BitVec.ofNat 64 off) n =
      s.mem.readN (enrBase s + BitVec.ofNat 64 off) n := by
  apply Discv5.ENREndpoint.X86_64.readN_congr
  intro i hi
  exact endpoint_input_byte entry near fits i hi

theorem endpoint_fields {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Discv5.ENREndpoint.X86_64.fields (endpointCallState s).mem
      (Discv5.ENREndpoint.X86_64.source (endpointCallState s)) =
    Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s) := by
  rw [show Discv5.ENREndpoint.X86_64.source (endpointCallState s) = enrBase s from (endpoint_call_registers s).1]
  have a := endpoint_input_read entry 120 8 (by omega) (by omega)
  have b := endpoint_input_read entry 80 4 (by omega) (by omega)
  have c := endpoint_input_read entry 88 8 (by omega) (by omega)
  have d := endpoint_input_read entry 96 8 (by omega) (by omega)
  have e := endpoint_input_read entry 104 8 (by omega) (by omega)
  have f := endpoint_input_read entry 112 8 (by omega) (by omega)
  change Discv5.ENREndpoint.RecordFields.mk _ _ _ _ _ _ = _
  simp only [Discv5.ENREndpoint.X86_64.fields, Mem.readSize, Size.bytes]
  rw [a, b, c, d, e, f]

end Discv5.NodeAdd.X86_64
