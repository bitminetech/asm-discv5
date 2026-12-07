import X86.Semantics
import Models.Discv5MsgFieldImage
import Proofs.Baseline
import Reference.Discv5MsgField

namespace Discv5.Model.MsgField.X86_64

open X86 Discv5.Baseline

def mem (base : GPR) (offset : Val) : Operand := .mem {base := some base, disp := offset}

/-- The local long-mode forms in the linked leaf. All consumed bytes are
checked by the decoder, including ModR/M, REX and immediate encodings. -/
def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8d :: 0x87 :: 0xe0 :: 0x5c :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .r8 {base := some .rdi, disp := 23776}, 7⟩
  | 0x4d :: 0x03 :: 0x40 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .r8) (mem .r8 8), 4⟩
  | 0x4d :: 0x8b :: 0x48 :: 0x18 :: _ => some ⟨.mov .q (.reg .r9) (mem .r8 24), 4⟩
  | 0xb9 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩
  | 0x4c :: 0x39 :: 0xc9 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
  | 0x73 :: delta :: _ => some ⟨.jcc .ae (delta.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x89 :: 0xc8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x05 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
  | 0x4c :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x74 :: delta :: _ => some ⟨.jcc .e (delta.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0xff :: 0xce :: _ => some ⟨.un .dec .q (.reg .rsi), 3⟩
  | 0x48 :: 0x03 :: 0x48 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .rcx) (mem .rax 24), 4⟩
  | 0xeb :: delta :: _ => some ⟨.jmp (.rel (delta.toBitVec.signExtend 64)), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.lea .q .r8 {base := some .rdi, disp := 23776}, 7⟩,
   ⟨.bin .add .q (.reg .r8) (mem .r8 8), 4⟩,
   ⟨.mov .q (.reg .r9) (mem .r8 24), 4⟩,
   ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩,
   ⟨.jcc .ae 24, 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩,
   ⟨.jcc .e 11, 2⟩,
   ⟨.un .dec .q (.reg .rsi), 3⟩,
   ⟨.bin .add .q (.reg .rcx) (mem .rax 24), 4⟩,
   ⟨.jmp (.rel (-29)), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 7, 11, 15, 20, 23, 25, 28, 32, 35, 38, 40, 43, 47, 49, 51]

theorem decode_image :
    offsets.map (fun offset => decode (Image.x86_64Bytes.drop offset)) =
      instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64Bytes.length] := by
  decide +kernel

def siteAt (off : Nat) : Option (Fin 16) :=
  (List.finRange 16).find? (fun site => offsets[site.val]! == off)

def instructionAt (site : Fin 16) : Instr := instructions[site.val]!
def sitePC (base : Address) (site : Fin 16) : Address := base + BitVec.ofNat 64 offsets[site.val]!

def codeBytes (m : Mem) (address : Address) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (m.read (address + BitVec.ofNat 64 i)))

def siteBytes (site : Fin 16) : List UInt8 :=
  (Image.x86_64Bytes.drop offsets[site.val]!).take (instructionAt site).len

def ImageLoaded (base : Address) (m : Mem) : Prop :=
  ∀ site, codeBytes m (sitePC base site) (instructionAt site).len = siteBytes site

def fetch (base : Address) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip (instructionAt site).len)

open Discv5.Reference.MsgField

def header (s : Cpu) : Address := s.regs.rdi + BitVec.ofNat 64 itemsOffset

def relativeRecords (s : Cpu) : Address := s.mem.readSize .q (header s + 8#64)

def tableBase (s : Cpu) : Address := header s + relativeRecords s

def subtreeCount (memory : Mem) (base : Address) (i : Nat) : Address :=
  memory.readSize .q (recordAddress base i + 24#64)

inductive DataRead where
  | input (address : Address) (size : Nat)
  | returnWord (address : Address)
  deriving DecidableEq

abbrev Observation := Address × Option DataRead

def observe (instruction : Instr) (s : Cpu) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  (s.rip, match instruction.op with
    | .mov .q (.reg _) (.mem ea) => some (.input (ea.addr s next) 8)
    | .bin .add .q (.reg _) (.mem ea) => some (.input (ea.addr s next) 8)
    | .ret => some (.returnWord s.regs.rsp)
    | _ => none)

def keptRegs (r : Regs) : Regs := { r with rax := 0, rcx := 0, r8 := 0, r9 := 0, rsi := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with
    regs := keptRegs s.regs
    rip := 0
    flags := { df := s.flags.df }
    oracle := { s.oracle with cursor := 0 } }

def Preserves (s next : Cpu) : Prop := protectedState next = protectedState s

inductive Replay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {tail : List Observation} (site : Fin 16)
      (here : s.rip = sitePC base site) (live : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (rest : Replay base (step (instructionAt site) s) tail final) :
    Replay base s (observe (instructionAt site) s :: tail) final

end Discv5.Model.MsgField.X86_64
