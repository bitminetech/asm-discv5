import ImportedProofs.Discv5ReseedX86_64.Image

namespace Discv5.Random.X86_64
open X86
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def archive : Array UInt8 :=
  #[0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x68, 0x48, 0x89, 0xfb, 0x48, 0x89, 0xf5, 0x49, 0x89, 0xd4, 0x4d, 0x85, 0xe4, 0x0f, 0x84, 0x88, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x04, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x10, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x70, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x43, 0x78, 0x48, 0x89, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x83, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x83, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x83, 0x90, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x83, 0x90, 0x00, 0x00, 0x00, 0x48, 0x89, 0xe7, 0x48, 0x8d, 0x74, 0x24, 0x40, 0xe8, 0x00, 0x00, 0x00, 0x00, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x49, 0x39, 0xcc, 0x49, 0x0f, 0x42, 0xcc, 0x49, 0x29, 0xcc, 0x48, 0x89, 0xef, 0x48, 0x8d, 0x74, 0x24, 0x40, 0xf3, 0xa4, 0x48, 0x89, 0xfd, 0xe9, 0x6f, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x68, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 32, 40, 49, 58, 62, 67, 71, 76, 83, 88, 95, 100, 107, 112, 115, 122, 125, 130, 135, 140, 143, 147, 150, 153, 158, 160, 163, 168, 172, 174, 176, 178, 180, 181, 182]
def extent : Nat := 183
def callOffset : Nat := 130
def continuation : Nat := 135

def image (displacement : UInt32) : Array UInt8 :=
  (archive.toList.take (callOffset + 1) ++
    ((List.range 4).map fun i => UInt8.ofNat (displacement.toNat / 256 ^ i)) ++
    (archive.toList.drop continuation)).toArray

/-- Four operand forms used by Random that the shared SHA decoder does not
    cover. Each pattern matches the entire x86 instruction encoding. -/
def decode (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  if bytes[offset]? = some 0x4d ∧ bytes[offset+1]? = some 0x85 ∧
      bytes[offset+2]? = some 0xe4 then
    some ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
  else if bytes[offset]? = some 0x49 ∧ bytes[offset+1]? = some 0x0f ∧
      bytes[offset+2]? = some 0x42 ∧ bytes[offset+3]? = some 0xcc then
    some ⟨.cmov .b .q .rcx (.reg .r12), 4⟩
  else if bytes[offset]? = some 0x49 ∧ bytes[offset+1]? = some 0x29 ∧
      bytes[offset+2]? = some 0xcc then
    some ⟨.bin .sub .q (.reg .r12) (.reg .rcx), 3⟩
  else if bytes[offset]? = some 0xf3 ∧ bytes[offset+1]? = some 0xa4 then
    some ⟨.repstrop .rep .movs .b, 2⟩
  else Discv5.Reseed.X86_64.decode bytes offset

def fetch (base : Val) (displacement : UInt32) (s : Cpu) : Option Instr := do
  let offset := (s.rip - base).toNat
  guard (offset ∈ offsets)
  let instruction ← decode (image displacement) offset
  guard (offset + instruction.len ≤ extent)
  guard ((List.range instruction.len).all fun j =>
    s.mem.read (s.rip + BitVec.ofNat 64 j) == (image displacement)[offset + j]!.toBitVec)
  return instruction

def Loaded (base : Val) (displacement : UInt32) (mem : Mem) : Prop :=
  ∀ i, i < extent → mem.read (base + BitVec.ofNat 64 i) = (image displacement)[i]!.toBitVec

def DirectCall (base target : Val) (displacement : UInt32) : Prop :=
  decode (image displacement) callOffset =
    some ⟨.call (.rel (target - (base + BitVec.ofNat 64 continuation))), 5⟩

theorem archive_length : archive.size = extent := rfl

theorem zero_displacement : image 0 = archive := rfl

theorem archive_widths :
    offsets.map (fun offset => ((decode archive offset).map Instr.len).getD 0) =
      [1, 1, 2, 2, 2, 2, 4, 3, 3, 3, 3, 6, 8, 9, 9, 4, 5, 4, 5, 7, 5, 7, 5, 7, 5, 3, 7, 3, 5, 5, 5, 3, 4, 3, 3, 5, 2, 3, 5, 4, 2, 2, 2, 2, 1, 1, 1] := by decide +kernel

theorem entered_call (base target : Val) (displacement : UInt32) (s : Cpu)
    (live : s.ms = none) (atCall : s.rip = base + BitVec.ofNat 64 callOffset)
    (address : canonical target = true) (relocation : DirectCall base target displacement) :
    ∃ i, decode (image displacement) callOffset = some i ∧
      X86.step i s = {s with
        regs := s.regs.set .rsp (s.regs.get .rsp - 8)
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (base + BitVec.ofNat 64 continuation)
        rip := target} := by
  refine ⟨_, relocation, ?_⟩
  have next : s.rip + 5#64 = base + BitVec.ofNat 64 continuation := by
    rw [atCall, BitVec.add_assoc]
    rfl
  have dest : base + BitVec.ofNat 64 continuation +
      (target - (base + BitVec.ofNat 64 continuation)) = target := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  simp [X86.step, Cpu.stopped, live, Cpu.push, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]
  simp only [next, dest, address, if_true]

end Discv5.Random.X86_64
