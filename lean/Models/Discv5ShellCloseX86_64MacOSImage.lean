import Models.Discv5ShellClockX86_64MacosImage

namespace Discv5.ShellClose.X86_64.MacOS

open X86
open Discv5.ShellClock.X86_64.Macos (imm32)

def mainImage : List UInt8 :=
  [0x53,0x55,0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57,0x48,0x83,0xec,0x08,
   0x48,0x89,0xfb,0x48,0x8b,0x03,0x48,0x83,0xf8,0xff,0x74,0x0e,
   0x48,0xc7,0x03,0xff,0xff,0xff,0xff,0x89,0xc7,0xe8,0xee,0x55,0,0,
   0x31,0xc0,0x48,0x83,0xc4,0x08,0x41,0x5f,0x41,0x5e,0x41,0x5d,
   0x41,0x5c,0x5d,0x5b,0xc3]

def stubImage : List UInt8 := [0xff,0x25,0xa4,0x42,0,0]

def helperImage : List UInt8 := [0x68,0x62,0,0,0,0xe9,0xaa,0xff,0xff,0xff]

def commonImage : List UInt8 := [0x4c,0x8d,0x1d,0xcb,0x42,0,0,0x41,0x53,0xff,0x25,0x1b,0x32,0,0]

def image : List UInt8 := mainImage ++ stubImage ++ helperImage ++ commonImage

def resume (base : Val) : Val := base + 40
def stubPC (base : Val) : Val := resume base + 0x55ee
def helperPC (base : Val) : Val := stubPC base + 0xc4
def commonPC (base : Val) : Val := helperPC base - 0x4c
def lazySlot (base : Val) : Val := stubPC base + 6 + 0x42a4
def loaderCookie (base : Val) : Val := commonPC base + 7 + 0x42cb
def binderSlot (base : Val) : Val := commonPC base + 15 + 0x321b
def bindIndex : Val := 0x62

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x03 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩
  | 0x48 :: 0x83 :: 0xf8 :: n :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0xc7 :: 0x03 :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (.mem {base := some .rbx}) (.imm (imm32 a b c d)), 7⟩
  | 0x89 :: 0xc7 :: _ => some ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x68 :: a :: b :: c :: d :: _ => some ⟨.push .q (.imm (imm32 a b c d)), 5⟩
  | 0xe9 :: a :: b :: c :: d :: _ => some ⟨.jmp (.rel (imm32 a b c d)), 5⟩
  | 0x4c :: 0x8d :: 0x1d :: a :: b :: c :: d :: _ =>
    some ⟨.lea .q .r11 {ripRel := true, disp := imm32 a b c d}, 7⟩
  | 0x41 :: 0x53 :: _ => some ⟨.push .q (.reg .r11), 2⟩
  | bytes => Discv5.ShellClock.X86_64.Macos.decode bytes

def mainWidths : List Nat := [1,1,2,2,2,2,4,3,3,4,2,7,2,5,2,4,2,2,2,2,1,1,1]

def mainOffsets : List Nat := [0,1,2,4,6,8,10,14,17,20,24,26,33,35,40,42,46,48,50,52,54,55,56]

inductive Site where
  | wrapper (index : Fin 23)
  | stub
  | helper (index : Fin 2)
  | common (index : Fin 3)
  deriving DecidableEq

def Site.offset : Site → Nat
  | .wrapper i => mainOffsets[i.val]!
  | .stub => 0
  | .helper i => [0,5][i.val]!
  | .common i => [0,7,9][i.val]!

def Site.width : Site → Nat
  | .wrapper i => mainWidths[i.val]!
  | .stub => 6
  | .helper _ => 5
  | .common i => [7,2,6][i.val]!

def Site.section : Site → List UInt8
  | .wrapper _ => mainImage
  | .stub => stubImage
  | .helper _ => helperImage
  | .common _ => commonImage

def Site.start (base : Val) : Site → Val
  | .wrapper _ => base
  | .stub => stubPC base
  | .helper _ => helperPC base
  | .common _ => commonPC base

def Site.address (base : Val) (i : Site) : Val := i.start base + BitVec.ofNat 64 i.offset

def Site.bytes (i : Site) : List UInt8 := (i.section.drop i.offset).take i.width

def Site.opcode (i : Site) : Instr := (decode i.bytes).getD ⟨.nop none, 1⟩

theorem Site.decoded (i : Site) : decode i.bytes = some i.opcode := by
  cases i with
  | wrapper idx => revert idx; decide +kernel
  | stub => decide +kernel
  | helper idx => revert idx; decide +kernel
  | common idx => revert idx; decide +kernel

theorem Site.fits (i : Site) : i.offset + i.width ≤ i.section.length := by
  cases i with
  | wrapper idx => revert idx; decide +kernel
  | stub => decide +kernel
  | helper idx => revert idx; decide +kernel
  | common idx => revert idx; decide +kernel

def ripJump (disp : Val) : Instr := ⟨.jmp (.indirect (.mem {ripRel := true, disp})), 6⟩

def decodeCovered (bytes : List UInt8) (offsets widths : List Nat) : Prop :=
  widths.scanl Nat.add 0 = offsets ++ [bytes.length] ∧
    (offsets.zip widths).all (fun (off, width) => (decode (bytes.drop off)).any (·.len == width))

theorem main_covered : decodeCovered mainImage mainOffsets mainWidths := by
  unfold decodeCovered
  decide +kernel

theorem stub_decoded : decode stubImage = some (ripJump 0x42a4) := by decide +kernel

theorem helper_decoded :
    decode helperImage = some ⟨.push .q (.imm bindIndex), 5⟩ ∧
    decode (helperImage.drop 5) = some ⟨.jmp (.rel (-0x56)), 5⟩ := by decide +kernel

theorem common_decoded :
    decode commonImage = some ⟨.lea .q .r11 {ripRel := true, disp := 0x42cb}, 7⟩ ∧
    decode (commonImage.drop 7) = some ⟨.push .q (.reg .r11), 2⟩ ∧
    decode (commonImage.drop 9) = some (ripJump 0x321b) := by decide +kernel

end Discv5.ShellClose.X86_64.MacOS
