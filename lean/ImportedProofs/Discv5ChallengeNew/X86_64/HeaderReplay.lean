import ImportedProofs.Discv5ChallengeNew.X86_64.Plain
import ImportedProofs.Discv5ChallengeNew.X86_64.NativeCalls

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

def endpointBlock : List Plain :=
  [.pointer .rdi .rbx 32 4, .pointer .rsi .r15 32 4, .literal .rdx 32]

def protocolBlock : List Plain :=
  [.pointer .rdi .rbx 88 4, .protocol, .literal .rdx 6]

def nonceBlock : List Plain :=
  [.pointer .rdi .rax 3 4, .pointer .rsi .r13 16 4, .literal .rdx 12]

def idNonceBlock : List Plain :=
  [.pointer .rbp .rax 2 4, .move .rdi .r12, .move .rsi .rbp, .literal .rdx 16]

def findBlock : List Plain := [.move .rdi .r15, .pointer .rsi .r13 40 4]

def sequenceBlock : List Plain := [.move .rsi .rax, .pointer .rdi .rbp 16 4, .literal .rdx 8]

def headerEvent (s : Cpu) (off len delta field : Nat) (value : Val) : Event :=
  atOffset s.rip off (saveByte (BitVec.ofNat 64 delta) value len)
    [⟨true, challenge s + BitVec.ofNat 64 field, 1⟩]

private theorem saved_header_byte {s v : Cpu} {sha d a} {off len delta field : Nat} {value : Val}
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fits : off + len ≤ extent) (site : off < extent)
    (decode : fetchAt off = some (saveByte (BitVec.ofNat 64 delta) value len))
    (destination : v.regs.rax + BitVec.ofNat 64 delta = challenge s + BitVec.ofNat 64 field)
    (inSlot : field < 135) :
    let after := step (saveByte (BitVec.ofNat 64 delta) value len) v
    wrapperFrames s sha v after [headerEvent s off len delta field value] ∧ WrapperPlacement (s := s) sha after (off + len) ∧
      after.regs.rax = v.regs.rax := by
  let byte := part (writtenSlot s) field 1
  have bounds := part_valid (written_slot_valid entry) inSlot (by change field + 1 ≤ 135; omega) (r := writtenSlot s)
  have stepEq := step_saveByte v phase.live (BitVec.ofNat 64 delta) value len
  have loc : v.regs.rax + BitVec.ofNat 64 delta = byte.base := destination
  have slotGrant (p : Val) (place : byte.Contains p) : Written s p :=
    slot_part_written entry (by decide : 0 < 1) (by omega : field + 1 ≤ 135) place
  have report : Random.X86_64.accesses (saveByte (BitVec.ofNat 64 delta) value len) v =
      some [⟨true, byte.base, 1⟩] := by
    simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses,
      saveByte, dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get, loc, Size.bytes]
  have effect := wrapper_linear entry phase listed fits site decode
    ⟨.mov .b (.mem { base := some .rax, disp := BitVec.ofNat 64 delta }) (.imm value), rfl⟩
    report ?_ (fun p write => single_write_grant (p := p) bounds slotGrant write)
    (by rw [stepEq]; rfl) (by rw [stepEq]; exact phase.live) (by rw [stepEq])
  · refine ⟨?_, effect.2, by rw [stepEq]⟩
    simpa only [headerEvent, atOffset, ← phase.pc] using effect.1
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark

def nonceEvents (s : Cpu) : List Event :=
  [headerEvent s 115 3 0 94 0, headerEvent s 118 4 1 95 1, headerEvent s 122 4 2 96 1] ++
  Plain.events s.rip 126 nonceBlock

theorem nonce_replay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 115) (result : v.regs.rax = challenge s + 94#64) :
    let out := executeLinear nonceCopy v
    wrapperFrames s sha v out (nonceEvents s) ∧ WrapperPlacement (s := s) sha out 139 := by
  obtain ⟨h0, p0, z0⟩ := saved_header_byte (delta := 0) (field := 94) (len := 3) (value := 0)
    entry phase (by decide) (by decide) (by decide) (by decide +kernel) (by simpa using result) (by decide)
  obtain ⟨h1, p1, z1⟩ := saved_header_byte (delta := 1) (field := 95) (len := 4) (value := 1)
    entry p0 (by decide) (by decide) (by decide) (by decide +kernel)
    (by rw [z0, result, BitVec.add_assoc]; rfl) (by decide)
  obtain ⟨h2, p2, _⟩ := saved_header_byte (delta := 2) (field := 96) (len := 4) (value := 1)
    entry p1 (by decide) (by decide) (by decide) (by decide +kernel)
    (by rw [z1, z0, result, BitVec.add_assoc]; rfl) (by decide)
  obtain ⟨prepare, ready⟩ := Plain.precise_block entry nonceBlock p2 (by decide +kernel)
  exact ⟨((h0.append h1).append h2).append prepare, ready⟩

def idNonceEvents (s : Cpu) : List Event :=
  [headerEvent s 144 3 0 109 0, headerEvent s 147 4 1 110 24] ++ Plain.events s.rip 151 idNonceBlock

theorem idNonce_replay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 144) (result : v.regs.rax = challenge s + 109#64) :
    let out := executeLinear secondDraw v
    wrapperFrames s sha v out (idNonceEvents s) ∧ WrapperPlacement (s := s) sha out 166 := by
  obtain ⟨h0, p0, z0⟩ := saved_header_byte (delta := 0) (field := 109) (len := 3) (value := 0)
    entry phase (by decide) (by decide) (by decide) (by decide +kernel) (by simpa using result) (by decide)
  obtain ⟨h1, p1, _⟩ := saved_header_byte (delta := 1) (field := 110) (len := 4) (value := 24)
    entry p0 (by decide) (by decide) (by decide) (by decide +kernel)
    (by rw [z0, result, BitVec.add_assoc]; rfl) (by decide)
  obtain ⟨prepare, ready⟩ := Plain.precise_block entry idNonceBlock p1 (by decide +kernel)
  exact ⟨(h0.append h1).append prepare, ready⟩

end Discv5.ChallengeNew.X86_64
