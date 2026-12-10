import Proofs.Discv5NodeAddX86_64EqualPrepare
import Requirements.Discv5ByteEqualX86_64

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside read_write_word offset_in)

theorem equal_call_registers {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    (equalCallState initial child).regs.rdi = stateBase initial + 72#64 ∧
    (equalCallState initial child).regs.rsi = enrBase initial ∧
    (equalCallState initial child).regs.rdx = 32#64 ∧
    (equalCallState initial child).regs.rsp = initial.regs.rsp - 96#64 ∧
    (equalCallState initial child).rip = childPC initial.rip .equal := by
  simp [equalCallState, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get,
    Value.writeView_q, equal_arguments entry run, BitVec.sub_sub]

theorem equal_call_return (initial child : Cpu) :
    Discv5.Requirements.ByteEqual.X86_64.returnPC (equalCallState initial child) =
      sitePC initial.rip ⟨20, by decide⟩ := by
  unfold Discv5.Requirements.ByteEqual.X86_64.returnPC Discv5.Requirements.ByteEqual.X86_64.stack equalCallState
  change (((equalArg4 initial child).mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64)
    (sitePC initial.rip ⟨20, by decide⟩)).readSize .q ((equalArg4 initial child).regs.rsp - 8#64)) = _
  exact read_write_word _ _ _

theorem equal_mem_outside {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (equalCallState initial child).mem.read p = initial.mem.read p := by
  change (((equalArg4 initial child).mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).read p) = _
  rw [(equal_arguments entry run).2.2.2]
  simp only [BitVec.sub_sub]
  change (((equalArg4 initial child).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [writeN_outside]
  · change child.mem.read p = _
    exact endpoint_result_outside entry run outside
  · intro j hj eq
    apply outside
    have h := slot_inside entry (n := 12) (by omega) (by omega) hj
    simpa [spillAddress] using eq ▸ h

theorem equal_loaded {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    Discv5.Model.ByteEqual.X86_64.ImageLoaded (childPC initial.rip .equal) (equalCallState initial child).mem := by
  intro site
  have loaded := entry.equalImage site
  rw [← loaded]
  unfold Discv5.Model.ByteEqual.X86_64.codeBytes
  apply List.map_congr_left
  intro i inRange
  rw [equal_mem_outside entry run]
  intro inStack
  have member : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .equal ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.Model.ByteEqual.Image.x86_64Bytes.length = 192 at h
    simp [Discv5.Model.ByteEqual.Image.x86_64Bytes] at h
  apply entry.stackSeparate (childCode initial .equal) (List.mem_append_right _ member) ne _ inStack
  have extent : ∀ site : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[site.val]! +
      Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len ≤ Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (entry.codeValid _ member) (show Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + i < _ by
    change Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + i < Discv5.Model.ByteEqual.Image.x86_64Bytes.length
    have h := extent site
    have q := List.mem_range.mp inRange
    omega)

theorem equal_call_direction {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    (equalCallState initial child).flags.df = false := by
  have kept := congrArg (fun q : Cpu => q.flags.df) run.2.2.1
  have h : child.flags.df = initial.flags.df := by
    change child.flags.df = _ at kept
    simpa [endpointCallState, setup5, setup4, setup3, setup2, setup1, movePC, frameState,
      Cpu.push, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.sub] using kept
  change child.flags.df = false
  exact h.trans entry.directionClear

theorem equal_regions {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    Discv5.Requirements.ByteEqual.X86_64.codeExtent (equalCallState initial child) = childCode initial .equal ∧
    Discv5.Requirements.ByteEqual.X86_64.leftExtent (equalCallState initial child) = ⟨stateBase initial + 72#64, 32⟩ ∧
    Discv5.Requirements.ByteEqual.X86_64.rightExtent (equalCallState initial child) = ⟨enrBase initial, 32⟩ ∧
    Discv5.Requirements.ByteEqual.X86_64.stackExtent (equalCallState initial child) = stackSlice initial 96 8 := by
  simp [Discv5.Requirements.ByteEqual.X86_64.codeExtent, Discv5.Requirements.ByteEqual.X86_64.leftExtent,
    Discv5.Requirements.ByteEqual.X86_64.rightExtent, Discv5.Requirements.ByteEqual.X86_64.stackExtent,
    Discv5.Requirements.ByteEqual.X86_64.left, Discv5.Requirements.ByteEqual.X86_64.right,
    Discv5.Requirements.ByteEqual.X86_64.stack, Discv5.Requirements.ByteEqual.X86_64.count,
    equal_call_registers entry run, childCode, childExtent, stackSlice]

theorem forward_slice (r : Region) (valid : r.Valid) (off width : Nat) (positive : 0 < width) (fits : off + width ≤ r.size) :
    (⟨r.base + BitVec.ofNat 64 off, width⟩ : Region).Valid ∧
    ∀ p, (⟨r.base + BitVec.ofNat 64 off, width⟩ : Region).Contains p → r.Contains p := by
  have top : r.base.toNat + r.size ≤ 2^64 := valid
  have offBound : off < 2^64 := by omega
  have addr : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offBound]
    rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · change (r.base + BitVec.ofNat 64 off).toNat + width ≤ 2^64
    rw [addr]
    omega
  · intro p h
    change (r.base + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧ p.toNat < (r.base + BitVec.ofNat 64 off).toNat + width at h
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.size
    rw [addr] at h
    omega

theorem equal_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Fin 14) :
    sitePC initial.rip ⟨20, by decide⟩ ≠
      Discv5.Model.ByteEqual.X86_64.sitePC (childPC initial.rip .equal) site := by
  have codeMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have valid := entry.codeValid _ codeMember
  have hi : initial.rip.toNat + 449 ≤ 2^64 := valid
  have low := entry.codeBelow
  have target : (childPC initial.rip .equal).toNat = initial.rip.toNat - 8512 := by
    change (initial.rip - 8512#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8512 ≤ initial.rip.toNat; omega)]
    rfl
  have ret : (sitePC initial.rip ⟨20, by decide⟩).toNat = initial.rip.toNat + 64 := by
    change (initial.rip + 64#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 64 < 2^64), Nat.mod_eq_of_lt (by omega : initial.rip.toNat + 64 < 2^64)]
  have bound : ∀ i : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[i.val]! < 8512 := by decide +kernel
  intro eq
  have eqNat := congrArg BitVec.toNat eq
  rw [ret] at eqNat
  unfold Discv5.Model.ByteEqual.X86_64.sitePC at eqNat
  rw [BitVec.toNat_add, target, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show Discv5.Model.ByteEqual.X86_64.offsets[site.val]! < 2^64 by have := bound site; omega),
    Nat.mod_eq_of_lt (show initial.rip.toNat - 8512 + Discv5.Model.ByteEqual.X86_64.offsets[site.val]! < 2^64 by have := bound site; have := initial.rip.isLt; omega)] at eqNat
  have := bound site
  omega

def equalAuthority (g : Grants) : Discv5.Requirements.ByteEqual.X86_64.Authority := ⟨g.read, g.exec⟩

theorem equal_entry {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    Discv5.Requirements.ByteEqual.X86_64.Entry (equalAuthority g) (equalCallState initial child) := by
  have reg := equal_regions entry run
  have codeMember : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have leftMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have rightMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have leftSlice := forward_slice (stateHeader initial) (entry.readValid _ leftMember) 72 32 (by omega) (by change 72 + 32 ≤ 2096; omega)
  have rightSlice := forward_slice (enrInput initial) (entry.readValid _ rightMember) 0 32 (by omega) (by change 0 + 32 ≤ 128; omega)
  have rightValid : (⟨enrBase initial, 32⟩ : Region).Valid := by simpa [enrInput] using rightSlice.1
  have rightSubset : ∀ p, (⟨enrBase initial, 32⟩ : Region).Contains p → (enrInput initial).Contains p := by
    simpa [enrInput] using rightSlice.2
  have stackPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨20, by decide⟩) := by
    have h := offset_in (entry.codeValid _ callerMember) (show 64 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(equal_call_registers entry run).2.2.2.2]
    exact equal_loaded entry run
  · rw [reg.1]
    exact entry.codeValid _ codeMember
  · rw [reg.1]
    exact entry.codeGrant _ codeMember
  · change child.ms = none
    exact run.1.2.2
  · rw [reg.2.1]
    exact leftSlice.1
  · rw [reg.2.2.1]
    exact rightValid
  · rw [reg.2.1]
    intro p inside
    exact entry.readGrant _ leftMember p (leftSlice.2 p inside)
  · rw [reg.2.2.1]
    intro p inside
    exact entry.readGrant _ rightMember p (rightSubset p inside)
  · rw [reg.2.2.2]
    exact stackPart.1
  · rw [reg.2.2.2]
    intro p inside
    exact entry.readGrant _ stackMember p (stackPart.2 p inside)
  · change (equalCallState initial child).regs.rsp.toNat % 16 = 8
    rw [(equal_call_registers entry run).2.2.2.1]
    have eq : (endpointCallState initial).regs.rsp = initial.regs.rsp - 96#64 := (endpoint_call_registers initial).2.2.1
    rw [← eq]
    exact endpoint_alignment entry
  · exact equal_call_direction entry run
  · rw [equal_call_return]
    exact retPermit.2
  · rw [equal_call_return]
    exact retPermit.1
  · intro site
    rw [equal_call_return, (equal_call_registers entry run).2.2.2.2]
    exact equal_return_outside entry site

end Discv5.NodeAdd.X86_64
