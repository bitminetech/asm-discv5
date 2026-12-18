import Models.Discv5ShellOpenX86_64MacOSImage

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellClock.X86_64.Windows (imm32)
open Discv5.ShellReceive.X86_64.Linux (signedByte load store lea)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def decode : List UInt8 → Option Instr
  | 0x49 :: 0x89 :: 0xc7 :: _ => some ⟨.mov .q (.reg .r15) (.reg .rax), 3⟩
  | 0x0f :: 0x88 :: a :: b :: c :: d :: _ => some ⟨.jcc .s (imm32 a b c d), 6⟩
  | 0x78 :: a :: _ => some ⟨.jcc .s (signedByte a), 2⟩
  | 0x4c :: 0x63 :: 0xe8 :: _ => some ⟨.movx .sign .q .d .r13 (.reg .rax), 3⟩
  | 0x44 :: 0x89 :: 0xef :: _ => some ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩
  | 0x48 :: 0x8d :: 0x8c :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨lea .rcx .rsp (imm32 a b c d), 8⟩
  | 0x41 :: 0xb8 :: a :: b :: c :: d :: _ =>
    some ⟨.mov .d (.reg .r8) (.imm (imm32 a b c d)), 6⟩
  | 0x89 :: 0xc2 :: _ => some ⟨.mov .d (.reg .rdx) (.reg .rax), 2⟩
  | 0x45 :: 0x8b :: 0x37 :: _ => some ⟨load .d .r14 .r15 0, 3⟩
  | bytes =>
    match Discv5.ShellOpen.X86_64.Linux.decode bytes with
    | some (.user instr) => some instr
    | _ => Discv5.ShellClose.X86_64.MacOS.decode bytes

abbrev Slot := Fin 85
def widths := (chunks .pinned).map List.length
def offsets := widths.scanl Nat.add 0
def bytesAt (i : Slot) : List UInt8 := ((body .pinned).drop offsets[i.val]!).take widths[i.val]!
def instruction (i : Slot) : Instr := (decode (bytesAt i)).getD ⟨.nop none, 1⟩

theorem loader (b : Build) :
    decode (commonCode b) = some ⟨.lea .q .r11 {ripRel := true, disp := cookie b - (common b + 7)}, 7⟩ ∧
    decode ((commonCode b).drop 7) = some ⟨.push .q (.reg .r11), 2⟩ ∧
    decode ((commonCode b).drop 9) = some (ripJump (binder b - (common b + 15))) ∧
    ∀ op, let i := route b op
      decode i.stubCode = some (ripJump (i.slot - (i.stub + 6))) ∧
      decode i.helperCode = some ⟨.push .q (.imm (BitVec.ofNat 64 i.index)), 5⟩ ∧
      decode (i.helperCode.drop 5) = some ⟨.jmp (.rel (common b - (i.helper + 10))), 5⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | (intro op; cases b <;> cases op <;> decide +kernel) | (cases b <;> decide +kernel)

theorem coverage (b : Build) : (body b).length = 338 ∧ (chunks b).map List.length = widths ∧
    offsets[85]! = 332 ∧ (body b).drop 332 = List.replicate 6 0x90 ∧
    (chunks b).all (fun bs => (decode bs).any (fun i => i.len == bs.length)) = true := by
  cases b <;> decide +kernel

theorem decoded : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel
theorem image_width : ∀ i : Slot, (instruction i).len = widths[i.val]! := by decide +kernel

def destinations (b : Build) : List (Nat × Val) :=
  (offsets.zip (chunks b)).filterMap fun (off, bytes) =>
    match decode bytes with
    | some ⟨.call (.rel delta), size⟩ => some (off, linkBase b + BitVec.ofNat 64 (off + size) + delta)
    | _ => none

theorem calls (b : Build) :
    destinations b = [(81, (route b .errnoAddress).stub), (136, (route b .socket).stub),
      (197, (route b .setOption).stub), (216, linkBase b - 384), (229, (route b .bind).stub),
      (263, (route b .name).stub), (280, linkBase b - 240), (297, (route b .close).stub)] := by
  cases b <;> decide +kernel

end Discv5.ShellOpen.X86_64.MacOS
