import Models.Discv5ShellEndpointX86_64Image
import Models.Discv5ShellSockaddrX86_64

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSockaddr.X86_64 (memory zeroRax setLength branch)

def inet6 : Profile → Address
  | .linux => 10
  | .windows => 23
  | .macos => 30

def compareFamily (value : Address) : Instr :=
  ⟨.bin .cmp .d (.reg .rcx) (.imm value), 3⟩

def compareMarker : Instr :=
  ⟨.bin .cmp .w (memory .rdi 18) (.imm (-1#64)), 5⟩

def mergePrefix : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .rcx), 3⟩

def portRotate : Instr := ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩

def familyOpcode (profile : Profile) : Instr :=
  if profile = .macos then ⟨.movx .zero .d .b .rcx (memory .rdi 1), 4⟩
  else ⟨.movx .zero .d .w .rcx (memory .rdi 0), 3⟩

def storeFamily (n : Address) : Instr := ⟨.mov .q (memory .rsi 8) (.imm n), 8⟩

def instructions (profile : Profile) : List Instr :=
  [zeroRax,
   ⟨.mov .q (memory .rsi 0) (.reg .rax), 3⟩, ⟨.mov .q (memory .rsi 8) (.reg .rax), 4⟩,
   ⟨.mov .q (memory .rsi 16) (.reg .rax), 4⟩, ⟨.mov .q (memory .rsi 24) (.reg .rax), 4⟩,
   ⟨.movx .zero .d .w .rcx (memory .rdi 2), 4⟩, portRotate,
   ⟨.mov .q (memory .rsi 0) (.reg .rcx), 3⟩, familyOpcode profile,
   compareFamily 2, branch 5, ⟨.mov .d (.reg .rdx) (memory .rdi 4), 3⟩, ⟨.jmp (.rel 28), 2⟩,
   compareFamily (inet6 profile), branch 70, ⟨.mov .q (.reg .rdx) (memory .rdi 8), 4⟩,
   ⟨.movx .zero .d .w .rcx (memory .rdi 16), 4⟩, mergePrefix, branch 27, compareMarker,
   branch 20, ⟨.mov .d (.reg .rdx) (memory .rdi 20), 3⟩, ⟨.mov .d (memory .rsi 16) (.reg .rdx), 3⟩,
   storeFamily 4, setLength 1, ⟨.ret, 1⟩, ⟨.mov .q (.reg .rdx) (memory .rdi 8), 4⟩,
   ⟨.mov .q (memory .rsi 16) (.reg .rdx), 4⟩, ⟨.mov .q (.reg .rdx) (memory .rdi 16), 4⟩,
   ⟨.mov .q (memory .rsi 24) (.reg .rdx), 4⟩, storeFamily 6, setLength 1, ⟨.ret, 1⟩,
   zeroRax, ⟨.ret, 1⟩]

private def disp (x : UInt8) : Address := x.toBitVec.signExtend 64
private def imm32 (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some zeroRax
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (memory .rsi 0) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x46 :: d :: _ => some ⟨.mov .q (memory .rsi (disp d)) (.reg .rax), 4⟩
  | 0x0f :: 0xb7 :: 0x4f :: d :: _ => some ⟨.movx .zero .d .w .rcx (memory .rdi (disp d)), 4⟩
  | 0x66 :: 0xc1 :: 0xc1 :: n :: _ => some ⟨.rot .rol .w (.reg .rcx) (.imm8 n.toBitVec), 4⟩
  | 0x48 :: 0x89 :: 0x0e :: _ => some ⟨.mov .q (memory .rsi 0) (.reg .rcx), 3⟩
  | 0x0f :: 0xb7 :: 0x0f :: _ => some ⟨.movx .zero .d .w .rcx (memory .rdi 0), 3⟩
  | 0x0f :: 0xb6 :: 0x4f :: d :: _ => some ⟨.movx .zero .d .b .rcx (memory .rdi (disp d)), 4⟩
  | 0x83 :: 0xf9 :: n :: _ => some (compareFamily (disp n))
  | 0x75 :: n :: _ => some (branch (disp n))
  | 0x8b :: 0x57 :: d :: _ => some ⟨.mov .d (.reg .rdx) (memory .rdi (disp d)), 3⟩
  | 0xeb :: n :: _ => some ⟨.jmp (.rel (disp n)), 2⟩
  | 0x48 :: 0x8b :: 0x57 :: d :: _ => some ⟨.mov .q (.reg .rdx) (memory .rdi (disp d)), 4⟩
  | 0x48 :: 0x09 :: 0xca :: _ => some mergePrefix
  | 0x66 :: 0x83 :: 0x7f :: d :: n :: _ => some ⟨.bin .cmp .w (memory .rdi (disp d)) (.imm (disp n)), 5⟩
  | 0x89 :: 0x56 :: d :: _ => some ⟨.mov .d (memory .rsi (disp d)) (.reg .rdx), 3⟩
  | 0x48 :: 0xc7 :: 0x46 :: d :: a :: b :: c :: e :: _ =>
    some ⟨.mov .q (memory .rsi (disp d)) (.imm (imm32 a b c e)), 8⟩
  | 0xb8 :: a :: b :: c :: d :: _ => some (setLength (imm32 a b c d))
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x89 :: 0x56 :: d :: _ => some ⟨.mov .q (memory .rsi (disp d)) (.reg .rdx), 4⟩
  | _ => none

theorem decoded (profile : Profile) :
    ((offsets profile).map fun offset => decode ((image profile).drop offset)) =
      (instructions profile).map some := by cases profile <;> decide +kernel

def memoryImage (profile : Profile) (base : Address) (m : Mem) : List UInt8 :=
  (List.range (image profile).length).map fun offset => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 offset))

def ImageLoaded (profile : Profile) (base : Address) (m : Mem) : Prop :=
  memoryImage profile base m = image profile

def fetch (profile : Profile) (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets profile then decode ((memoryImage profile base s.mem).drop off) else none

def observe (s : Cpu) (i : Instr) : Access :=
  match i.op with
  | .bin .cmp size (.mem ea) _ => ⟨s.rip, i.len, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), size.bytes), none⟩
  | _ => Discv5.ShellSockaddr.X86_64.observe s i

inductive Completed (profile : Profile) (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | returned {s : Cpu} (atReturn : s.rip = stop) : Completed profile base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
      s.ms = none → s.rip ≠ stop → fetch profile base s = some i →
      Completed profile base stop (step i s) tail final → Completed profile base stop s (observe s i :: tail) final

end Discv5.ShellEndpoint.X86_64
