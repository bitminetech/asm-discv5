import X86.Semantics
import Models.Discv5LoadBEImage

namespace Discv5.LoadBE.X86_64

open X86

/-- Restricted decoder for the long-mode instruction forms used in this symbol.
Fixed prefixes and ModRM bytes select registers. Variable immediate and displacement
bytes are read from the supplied machine bytes. -/
def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x74 :: distance :: _ => some ⟨.jcc .e (distance.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0xc1 :: 0xe0 :: amount :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 amount.toBitVec), 4⟩
  | 0x0f :: 0xb6 :: 0x0f :: _ => some ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
  | 0x48 :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x48 :: 0xff :: 0xc7 :: _ => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0x48 :: 0xff :: 0xce :: _ => some ⟨.un .dec .q (.reg .rsi), 3⟩
  | 0xeb :: distance :: _ => some ⟨.jmp (.rel (distance.toBitVec.signExtend 64)), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def test : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
def branch : Instr := ⟨.jcc .e 18, 2⟩
def shiftByte : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 8), 4⟩
def loadByte : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
def combine : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩
def advancePointer : Instr := ⟨.un .inc .q (.reg .rdi), 3⟩
def decreaseCount : Instr := ⟨.un .dec .q (.reg .rsi), 3⟩
def again : Instr := ⟨.jmp (.rel (-23)), 2⟩
def ret : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [clear, test, branch, shiftByte, loadByte, combine, advancePointer, decreaseCount, again, ret]

def offsets : List Nat := [0, 2, 5, 7, 11, 14, 17, 20, 23, 25]

def byteImage : List UInt8 := Image.x86_64Bytes.map UInt8.ofBitVec

theorem image_decode :
    offsets.map (fun offset => decode (byteImage.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Val) (memory : Mem) : Prop := memoryImage base memory = byteImage

/-- Select and decode the suffix at the current IP from a snapshot of the linked symbol's
mapped byte extent. The decoder consumes only the leading instruction. -/
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

end Discv5.LoadBE.X86_64
