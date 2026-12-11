import Proofs.X86_64.NativeEqual

namespace Discv5.Reseed.X86_64
open X86
open Crypto.X86_64 (decodeAt)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def archive : Array UInt8 := #[0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x68, 0x48, 0x89, 0xfb, 0x48, 0xc7, 0x04, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x10, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x70, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x43, 0x78, 0x48, 0x89, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x83, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x83, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x06, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x46, 0x08, 0x48, 0x89, 0x44, 0x24, 0x40, 0x48, 0x8b, 0x46, 0x10, 0x48, 0x89, 0x44, 0x24, 0x48, 0x48, 0x8b, 0x46, 0x18, 0x48, 0x89, 0x44, 0x24, 0x50, 0x48, 0x89, 0xe7, 0x48, 0x8d, 0x73, 0x70, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x68, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]
def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 25, 34, 43, 47, 52, 56, 61, 68, 73, 80, 85, 88, 93, 97, 102, 106, 111, 115, 120, 123, 127, 132, 136, 138, 140, 142, 144, 145, 146]
def extent : Nat := 147
def callOffset : Nat := 127
def callReturnOffset : Nat := 132

def decode (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  if bytes[offset]? == some 0xe8 then
    do
      let a ← bytes[offset + 1]?
      let b ← bytes[offset + 2]?
      let c ← bytes[offset + 3]?
      let d ← bytes[offset + 4]?
      let delta := (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64
      return ⟨.call (.rel delta), 5⟩
  else decodeAt bytes offset

def image (branch : UInt32) : Array UInt8 :=
  (archive.toList.take 128 ++
    ((List.range 4).map fun i => UInt8.ofNat (branch.toNat / 256 ^ i)) ++
    (archive.toList.drop 132)).toArray

def fetch (base : Val) (branch : UInt32) (s : Cpu) : Option Instr := do
  let offset := (s.rip - base).toNat
  guard (offset ∈ offsets)
  let instruction ← decode (image branch) offset
  guard (offset + instruction.len ≤ extent)
  guard ((List.range instruction.len).all fun j =>
    s.mem.read (s.rip + BitVec.ofNat 64 j) == (image branch)[offset + j]!.toBitVec)
  return instruction

theorem archive_length : archive.size = extent := rfl

theorem zero_displacement : image 0 = archive := rfl

set_option cbv.warning false in
theorem archive_offsets : offsets.map (fun offset => ((decode archive offset).map Instr.len).getD 0) =
  [1,1,2,2,2,2,4,3,8,9,9,4,5,4,5,7,5,7,5,3,5,4,5,4,5,4,5,3,4,5,4,2,2,2,2,1,1,1] := by cbv

theorem archive_call : (decode archive callOffset).map Instr.len = some 5 := rfl


structure CallRelocation (base destination : Val) (branch : UInt32) : Prop where
  direct : decode (image branch) callOffset =
    some ⟨.call (.rel (destination - (base + 132))), 5⟩

theorem enter_sha (base destination : Val) (branch : UInt32) (s : Cpu)
    (live : s.ms = none) (atCall : s.rip = base + 127)
    (address : canonical destination = true) (relocation : CallRelocation base destination branch) :
    ∃ i, decode (image branch) callOffset = some i ∧
      X86.step i s = {s with
        regs := s.regs.set .rsp (s.regs.get .rsp - 8)
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (base + 132)
        rip := destination} := by
  refine ⟨_, relocation.direct, ?_⟩
  have next : s.rip + 5#64 = base + 132#64 := by
    rw [atCall, BitVec.add_assoc]
    rfl
  have target : base + 132#64 + (destination - (base + 132#64)) = destination := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  simp [X86.step, Cpu.stopped, live, Cpu.push, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]
  simp only [next, target, address, if_true]

end Discv5.Reseed.X86_64
