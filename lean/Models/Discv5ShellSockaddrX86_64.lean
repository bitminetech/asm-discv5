import Models.Discv5ShellSockaddrX86_64Image
import Models.Discv5ActionX86_64

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)

def memory (base : GPR) (offset : Address) : Operand :=
  .mem { base := some base, disp := offset }

def cmp (r : GPR) (value : Address) : Instr :=
  ⟨.bin .cmp .q (.reg r) (.imm value), 4⟩

def branch (delta : Address) : Instr := ⟨.jcc .ne delta, 2⟩

def setLength (length : Address) : Instr := ⟨.mov .d (.reg .rax) (.imm length), 5⟩

def familyWord (profile : Profile) (v6 : Bool) : Address :=
  if v6 then if profile = .windows then 23 else 10 else 2

def header (profile : Profile) (v6 : Bool) : List Instr :=
  match profile with
  | .macos =>
    [⟨.mov .b (memory .rdx 0) (.imm (if v6 then 28 else 16)), 3⟩,
     ⟨.mov .b (memory .rdx 1) (.imm (if v6 then 30 else 2)), 4⟩]
  | .linux | .windows => [⟨.mov .w (memory .rdx 0) (.imm (familyWord profile v6)), 5⟩]

def ip4Load : Instr := ⟨.mov .d (.reg .rcx) (memory .rdi 16), 3⟩
def storePort : Instr := ⟨.mov .w (memory .rdx 2) (.reg .r9), 5⟩
def zeroRax : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def portRotate : Instr := ⟨.rot .rol .w (.reg .r9) (.imm8 8), 5⟩

def instructions (profile : Profile) : List Instr :=
  let pad : Address := if profile = .macos then 2 else 0
  [⟨.mov .q (.reg .r8) (memory .rdi 8), 4⟩, ⟨.movx .zero .d .w .r9 (memory .rdi 0), 4⟩,
   portRotate, zeroRax, ⟨.mov .q (memory .rdx 0) (.reg .rax), 3⟩,
   ⟨.mov .q (memory .rdx 8) (.reg .rax), 4⟩, ⟨.mov .q (memory .rdx 16) (.reg .rax), 4⟩,
   ⟨.mov .q (memory .rdx 24) (.reg .rax), 4⟩,
   cmp .rsi 4, branch (28 + pad), cmp .r8 4, branch (90 + 2*pad)] ++
  header profile false ++ [storePort, ip4Load, ⟨.mov .d (memory .rdx 4) (.reg .rcx), 3⟩,
    setLength 16, ⟨.ret, 1⟩, cmp .rsi 6, branch (62 + pad)] ++
  header profile true ++ [storePort, cmp .r8 6, branch 22,
    ⟨.mov .q (.reg .rcx) (memory .rdi 16), 4⟩, ⟨.mov .q (memory .rdx 8) (.reg .rcx), 4⟩,
    ⟨.mov .q (.reg .rcx) (memory .rdi 24), 4⟩, ⟨.mov .q (memory .rdx 16) (.reg .rcx), 4⟩,
    setLength 28, ⟨.ret, 1⟩, cmp .r8 4, branch 18,
    ⟨.mov .w (memory .rdx 18) (.imm 65535), 6⟩, ip4Load,
    ⟨.mov .d (memory .rdx 20) (.reg .rcx), 3⟩, setLength 28, ⟨.ret, 1⟩,
    zeroRax, ⟨.ret, 1⟩]

private def byte (x : UInt8) : Address := x.toBitVec.zeroExtend 64
private def half (a b : UInt8) : Address := (b.toBitVec ++ a.toBitVec).zeroExtend 64
private def word (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x47 :: d :: _ => some ⟨.mov .q (.reg .r8) (memory .rdi (d.toBitVec.signExtend 64)), 4⟩
  | 0x44 :: 0x0f :: 0xb7 :: 0x0f :: _ => some ⟨.movx .zero .d .w .r9 (memory .rdi 0), 4⟩
  | 0x66 :: 0x41 :: 0xc1 :: 0xc1 :: n :: _ => some ⟨.rot .rol .w (.reg .r9) (.imm8 n.toBitVec), 5⟩
  | 0x31 :: 0xc0 :: _ => some zeroRax
  | 0x48 :: 0x89 :: 0x02 :: _ => some ⟨.mov .q (memory .rdx 0) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x42 :: d :: _ => some ⟨.mov .q (memory .rdx (d.toBitVec.signExtend 64)) (.reg .rax), 4⟩
  | 0x48 :: 0x83 :: 0xfe :: v :: _ => some (cmp .rsi (v.toBitVec.signExtend 64))
  | 0x49 :: 0x83 :: 0xf8 :: v :: _ => some (cmp .r8 (v.toBitVec.signExtend 64))
  | 0x75 :: d :: _ => some (branch (d.toBitVec.signExtend 64))
  | 0x66 :: 0xc7 :: 0x02 :: a :: b :: _ => some ⟨.mov .w (memory .rdx 0) (.imm (half a b)), 5⟩
  | 0x66 :: 0xc7 :: 0x42 :: d :: a :: b :: _ => some ⟨.mov .w (memory .rdx (d.toBitVec.signExtend 64)) (.imm (half a b)), 6⟩
  | 0xc6 :: 0x02 :: v :: _ => some ⟨.mov .b (memory .rdx 0) (.imm (byte v)), 3⟩
  | 0xc6 :: 0x42 :: d :: v :: _ => some ⟨.mov .b (memory .rdx (d.toBitVec.signExtend 64)) (.imm (byte v)), 4⟩
  | 0x66 :: 0x44 :: 0x89 :: 0x4a :: d :: _ => some ⟨.mov .w (memory .rdx (d.toBitVec.signExtend 64)) (.reg .r9), 5⟩
  | 0x8b :: 0x4f :: d :: _ => some ⟨.mov .d (.reg .rcx) (memory .rdi (d.toBitVec.signExtend 64)), 3⟩
  | 0x89 :: 0x4a :: d :: _ => some ⟨.mov .d (memory .rdx (d.toBitVec.signExtend 64)) (.reg .rcx), 3⟩
  | 0xb8 :: a :: b :: c :: d :: _ => some (setLength (word a b c d))
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x8b :: 0x4f :: d :: _ => some ⟨.mov .q (.reg .rcx) (memory .rdi (d.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x89 :: 0x4a :: d :: _ => some ⟨.mov .q (memory .rdx (d.toBitVec.signExtend 64)) (.reg .rcx), 4⟩
  | _ => none

theorem decoded (profile : Profile) :
    (profile.offsets.map fun offset => decode (profile.image.drop offset)) =
      (instructions profile).map some := by
  cases profile <;> decide +kernel

def memoryImage (profile : Profile) (base : Address) (m : Mem) : List UInt8 :=
  (List.range profile.image.length).map fun offset => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 offset))

def ImageLoaded (profile : Profile) (base : Address) (m : Mem) : Prop :=
  memoryImage profile base m = profile.image

def fetch (profile : Profile) (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ profile.offsets then decode ((memoryImage profile base s.mem).drop off)
  else none

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov sz (.reg _) (.mem a) | .movx _ _ sz _ (.mem a) =>
    ⟨s.rip, i.len, some (a.addr s next, sz.bytes), none⟩
  | .mov sz (.mem a) _ => ⟨s.rip, i.len, none, some (a.addr s next, sz.bytes)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Completed (profile : Profile) (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | returned {s : Cpu} (atReturn : s.rip = stop) : Completed profile base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
      s.ms = none → s.rip ≠ stop → fetch profile base s = some i →
      Completed profile base stop (step i s) tail final → Completed profile base stop s (observe s i :: tail) final

end Discv5.ShellSockaddr.X86_64
