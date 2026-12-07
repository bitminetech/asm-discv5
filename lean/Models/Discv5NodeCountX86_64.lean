import X86.Semantics
import Models.Discv5NodeCountImage
import Proofs.Baseline
import Reference.Discv5NodeCount

namespace Discv5.Model.NodeCount.X86_64

open X86 Discv5.Baseline

def mem (base : GPR) (offset : Val) : Operand := .mem {base := some base, disp := offset}

/-- The local long-mode forms in the linked leaf. All consumed bytes are
checked by the decoder, including ModR/M, REX and immediate encodings. -/
def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .r8) (mem .rdi 8), 4⟩
  | 0x49 :: 0x81 :: 0xc0 :: 0x30 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r8) (.imm 2096), 7⟩
  | 0x41 :: 0xb9 :: 0xba :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r9) (.imm 442), 6⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x45 :: 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  | 0x45 :: 0x31 :: 0xdb :: _ => some ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x48 :: 0x68 :: _ => some ⟨.movx .zero .d .b .rcx (mem .r8 104), 5⟩
  | 0x85 :: 0xc9 :: _ => some ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x75 :: delta :: _ => some ⟨.jcc .ne (delta.toBitVec.signExtend 64), 2⟩
  | 0x4d :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
  | 0x4d :: 0x89 :: 0xc2 :: _ => some ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩
  | 0xeb :: delta :: _ => some ⟨.jmp (.rel (delta.toBitVec.signExtend 64)), 2⟩
  | 0x48 :: 0x39 :: 0xd1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x48 :: 0x69 :: _ => some ⟨.movx .zero .d .b .rcx (mem .r8 105), 5⟩
  | 0x48 :: 0x39 :: 0xf1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0x4d :: 0x85 :: 0xdb :: _ => some ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩
  | 0x74 :: delta :: _ => some ⟨.jcc .e (delta.toBitVec.signExtend 64), 2⟩
  | 0x49 :: 0x8b :: 0x48 :: 0x78 :: _ => some ⟨.mov .q (.reg .rcx) (mem .r8 120), 4⟩
  | 0x49 :: 0x3b :: 0x4b :: 0x78 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (mem .r11 120), 4⟩
  | 0x73 :: delta :: _ => some ⟨.jcc .ae (delta.toBitVec.signExtend 64), 2⟩
  | 0x4d :: 0x89 :: 0xc3 :: _ => some ⟨.mov .q (.reg .r11) (.reg .r8), 3⟩
  | 0x49 :: 0x81 :: 0xc0 :: 0xc0 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r8) (.imm 448), 7⟩
  | 0x49 :: 0xff :: 0xc9 :: _ => some ⟨.un .dec .q (.reg .r9), 3⟩
  | 0x4c :: 0x89 :: 0xd2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .r10), 3⟩
  | 0x4c :: 0x89 :: 0xd9 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .r8) (mem .rdi 8), 4⟩,
   ⟨.bin .add .q (.reg .r8) (.imm 2096), 7⟩,
   ⟨.mov .d (.reg .r9) (.imm 442), 6⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩,
   ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩,
   ⟨.movx .zero .d .b .rcx (mem .r8 104), 5⟩,
   ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.jcc .ne 10, 2⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩,
   ⟨.jcc .ne 41, 2⟩,
   ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩,
   ⟨.jmp (.rel 36), 2⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩,
   ⟨.jcc .ne 31, 2⟩,
   ⟨.movx .zero .d .b .rcx (mem .r8 105), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩,
   ⟨.jcc .ne 21, 2⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩,
   ⟨.jcc .e 10, 2⟩,
   ⟨.mov .q (.reg .rcx) (mem .r8 120), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (mem .r11 120), 4⟩,
   ⟨.jcc .ae 3, 2⟩,
   ⟨.mov .q (.reg .r11) (.reg .r8), 3⟩,
   ⟨.bin .add .q (.reg .r8) (.imm 448), 7⟩,
   ⟨.un .dec .q (.reg .r9), 3⟩,
   ⟨.jcc .ne (-67), 2⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r10), 3⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 11, 17, 19, 22, 25, 30, 32, 34, 37, 39, 42, 44, 47, 49, 54, 57, 59, 62, 65, 67, 71, 75, 77, 80, 87, 90, 92, 95, 98]

theorem decode_image :
    offsets.map (fun offset => decode (Image.x86_64Bytes.drop offset)) =
      instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64Bytes.length] := by
  decide +kernel

def siteAt (off : Nat) : Option (Fin 31) :=
  (List.finRange 31).find? (fun site => offsets[site.val]! == off)

def instructionAt (site : Fin 31) : Instr := instructions[site.val]!
def sitePC (base : Address) (site : Fin 31) : Address := base + BitVec.ofNat 64 offsets[site.val]!

def codeBytes (m : Mem) (address : Address) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (m.read (address + BitVec.ofNat 64 i)))

def siteBytes (site : Fin 31) : List UInt8 :=
  (Image.x86_64Bytes.drop offsets[site.val]!).take (instructionAt site).len

def ImageLoaded (base : Address) (m : Mem) : Prop :=
  ∀ site, codeBytes m (sitePC base site) (instructionAt site).len = siteBytes site

def fetch (base : Address) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip (instructionAt site).len)

def tableBase (s : Cpu) : Address := s.mem.readSize .q (s.regs.rdi + 8) + 2096

def slotAt (memory : Mem) (table : Address) (index : Nat) : Reference.NodeCount.Slot :=
  let slot := Reference.NodeCount.slotAddress table index
  ⟨memory.read (slot + 104), memory.read (slot + 105), memory.readSize .q (slot + 120)⟩

inductive DataRead where
  | input (address : Address) (size : Nat)
  | returnWord (address : Address)
  deriving DecidableEq

abbrev Observation := Address × Option DataRead

def observe (instruction : Instr) (s : Cpu) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  (s.rip, match instruction.op with
    | .mov .q (.reg _) (.mem ea) => some (.input (ea.addr s next) 8)
    | .movx .zero .d .b _ (.mem ea) => some (.input (ea.addr s next) 1)
    | .bin .cmp .q (.reg _) (.mem ea) => some (.input (ea.addr s next) 8)
    | .ret => some (.returnWord s.regs.rsp)
    | _ => none)

def keptRegs (r : Regs) : Regs := { r with rax := 0, rcx := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0, rdx := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with
    regs := keptRegs s.regs
    rip := 0
    flags := { df := s.flags.df }
    oracle := { s.oracle with cursor := 0 } }

def Preserves (s next : Cpu) : Prop := protectedState next = protectedState s

inductive Replay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {tail : List Observation} (site : Fin 31)
      (here : s.rip = sitePC base site) (live : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (rest : Replay base (step (instructionAt site) s) tail final) :
    Replay base s (observe (instructionAt site) s :: tail) final

end Discv5.Model.NodeCount.X86_64
