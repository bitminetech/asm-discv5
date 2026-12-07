import X86.Semantics
import Models.Discv5NodeRemoveImage
import Proofs.Baseline
import Reference.Discv5NodeRemove

namespace Discv5.Model.NodeRemove.X86_64

open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (slots slotSize slotAddress)
open Discv5.Reference.NodeRemove (Store)

def mem (base : GPR) (offset : Val) : Operand := .mem {base := some base, disp := offset}

/-- Local long-mode decode checks every consumed byte in the linked leaf. -/
def decode : List UInt8 → Option Instr
  | 0x0f :: 0xb6 :: 0x46 :: 0x68 :: _ => some ⟨.movx .zero .d .b .rax (mem .rsi 104), 4⟩
  | 0x0f :: 0xb6 :: 0x56 :: 0x69 :: _ => some ⟨.movx .zero .d .b .rdx (mem .rsi 105), 4⟩
  | 0xc6 :: 0x46 :: 0x68 :: 0x00 :: _ => some ⟨.mov .b (mem .rsi 104) (.imm 0), 4⟩
  | 0x83 :: 0xf8 :: 0x01 :: _ => some ⟨.bin .cmp .d (.reg .rax) (.imm 1), 3⟩
  | 0x75 :: delta :: _ => some ⟨.jcc .ne (delta.toBitVec.signExtend 64), 2⟩
  | 0x4c :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .r8) (mem .rdi 8), 4⟩
  | 0x49 :: 0x81 :: 0xc0 :: 0x30 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r8) (.imm 2096), 7⟩
  | 0x41 :: 0xb9 :: 0xba :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r9) (.imm 442), 6⟩
  | 0x45 :: 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  | 0x41 :: 0x80 :: 0x78 :: 0x68 :: 0x02 :: _ => some ⟨.bin .cmp .b (mem .r8 104) (.imm 2), 5⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x48 :: 0x69 :: _ => some ⟨.movx .zero .d .b .rcx (mem .r8 105), 5⟩
  | 0x39 :: 0xd1 :: _ => some ⟨.bin .cmp .d (.reg .rcx) (.reg .rdx), 2⟩
  | 0x4d :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
  | 0x74 :: delta :: _ => some ⟨.jcc .e (delta.toBitVec.signExtend 64), 2⟩
  | 0x49 :: 0x8b :: 0x48 :: 0x78 :: _ => some ⟨.mov .q (.reg .rcx) (mem .r8 120), 4⟩
  | 0x49 :: 0x3b :: 0x4a :: 0x78 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (mem .r10 120), 4⟩
  | 0x72 :: delta :: _ => some ⟨.jcc .b (delta.toBitVec.signExtend 64), 2⟩
  | 0x4d :: 0x89 :: 0xc2 :: _ => some ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩
  | 0x49 :: 0x81 :: 0xc0 :: 0xc0 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r8) (.imm 448), 7⟩
  | 0x49 :: 0xff :: 0xc9 :: _ => some ⟨.un .dec .q (.reg .r9), 3⟩
  | 0x41 :: 0xc6 :: 0x42 :: 0x68 :: 0x01 :: _ => some ⟨.mov .b (mem .r10 104) (.imm 1), 5⟩
  | 0x41 :: 0xc6 :: 0x42 :: 0x6a :: 0x00 :: _ => some ⟨.mov .b (mem .r10 106) (.imm 0), 5⟩
  | 0x41 :: 0xc6 :: 0x42 :: 0x6b :: 0x00 :: _ => some ⟨.mov .b (mem .r10 107) (.imm 0), 5⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (mem .rdi 24), 4⟩
  | 0x49 :: 0x89 :: 0x82 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .r10 128) (.reg .rax), 7⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.movx .zero .d .b .rax (mem .rsi 104), 4⟩,
   ⟨.movx .zero .d .b .rdx (mem .rsi 105), 4⟩,
   ⟨.mov .b (mem .rsi 104) (.imm 0), 4⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 1), 3⟩,
   ⟨.jcc .ne 97, 2⟩,
   ⟨.mov .q (.reg .r8) (mem .rdi 8), 4⟩,
   ⟨.bin .add .q (.reg .r8) (.imm 2096), 7⟩,
   ⟨.mov .d (.reg .r9) (.imm 442), 6⟩,
   ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩,
   ⟨.bin .cmp .b (mem .r8 104) (.imm 2), 5⟩,
   ⟨.jcc .ne 27, 2⟩,
   ⟨.movx .zero .d .b .rcx (mem .r8 105), 5⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.reg .rdx), 2⟩,
   ⟨.jcc .ne 18, 2⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩,
   ⟨.jcc .e 10, 2⟩,
   ⟨.mov .q (.reg .rcx) (mem .r8 120), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (mem .r10 120), 4⟩,
   ⟨.jcc .b 3, 2⟩,
   ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩,
   ⟨.bin .add .q (.reg .r8) (.imm 448), 7⟩,
   ⟨.un .dec .q (.reg .r9), 3⟩,
   ⟨.jcc .ne (-46), 2⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩,
   ⟨.jcc .e 26, 2⟩,
   ⟨.mov .b (mem .r10 104) (.imm 1), 5⟩,
   ⟨.mov .b (mem .r10 106) (.imm 0), 5⟩,
   ⟨.mov .b (mem .r10 107) (.imm 0), 5⟩,
   ⟨.mov .q (.reg .rax) (mem .rdi 24), 4⟩,
   ⟨.mov .q (mem .r10 128) (.reg .rax), 7⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 8, 12, 15, 17, 21, 28, 34, 37, 42, 44, 49, 51, 53, 56, 58, 62, 66, 68, 71, 78, 81, 83, 86, 88, 93, 98, 103, 107, 114]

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

inductive Access where
  | read (address : Address) (size : Nat)
  | write (address : Address) (size : Nat)
  | returnWord (address : Address)
  deriving DecidableEq

abbrev Observation := Address × Option Access

def observe (instruction : Instr) (s : Cpu) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  (s.rip, match instruction.op with
    | .mov .q (.reg _) (.mem ea) => some (.read (ea.addr s next) 8)
    | .movx .zero .d .b _ (.mem ea) => some (.read (ea.addr s next) 1)
    | .bin .cmp .b (.mem ea) (.imm _) => some (.read (ea.addr s next) 1)
    | .bin .cmp .q (.reg _) (.mem ea) => some (.read (ea.addr s next) 8)
    | .mov .b (.mem ea) (.imm _) => some (.write (ea.addr s next) 1)
    | .mov .q (.mem ea) (.reg _) => some (.write (ea.addr s next) 8)
    | .ret => some (.returnWord s.regs.rsp)
    | _ => none)

def keptRegs (r : Regs) : Regs :=
  { r with rax := 0, rcx := 0, rdx := 0, r8 := 0, r9 := 0, r10 := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with
    regs := keptRegs s.regs
    rip := 0
    flags := { df := s.flags.df }
    mem := default
    oracle := { s.oracle with cursor := 0 } }

def Preserves (s next : Cpu) : Prop := protectedState next = protectedState s

inductive Replay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {tail : List Observation} (site : Fin 31)
      (here : s.rip = sitePC base site) (live : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (rest : Replay base (step (instructionAt site) s) tail final) :
    Replay base s (observe (instructionAt site) s :: tail) final

structure Cursor (base : Address) (site : Fin 31) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  here : s.rip = sitePC base site
  live : s.ms = none

def scratch (s : Cpu) : Address := s.regs.rdi
def removed (s : Cpu) : Address := s.regs.rsi
def currentTime (s : Cpu) : Address := s.mem.readSize .q (scratch s + 24#64)
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def initialMarker (s : Cpu) : BitVec 8 := s.mem.read (removed s + 104#64)
def initialBucket (s : Cpu) : BitVec 8 := s.mem.read (removed s + 105#64)
def clear (s : Cpu) : Mem := s.mem.write (removed s + 104#64) 0

def applyStore (m : Mem) : Store → Mem
  | .byte a v => m.write a v
  | .word a v => m.writeSize .q a v

def codeExtent (base : Address) : Region := ⟨base, 115⟩
def scratchExtent (s : Cpu) : Region := ⟨scratch s, 32⟩
def stackExtent (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

abbrev inputData (s : Cpu) := slotAt s.mem (tableBase s)

def tableExtent (table : Address) : Region := ⟨table, slots * slotSize⟩

structure CallEntry (s : Cpu) (index : Nat) : Prop where
  start : Cursor s.rip 0 s
  canonicalSites : ∀ site : Fin 31, canonical (sitePC s.rip site) = true
  selected : removed s = slotAddress (tableBase s) index
  inside : index < slots
  codeValid : (codeExtent s.rip).Valid
  scratchValid : (scratchExtent s).Valid
  stackValid : (stackExtent s).Valid
  tableValid : (tableExtent (tableBase s)).Valid
  codeTable : (codeExtent s.rip).Disjoint (tableExtent (tableBase s))
  scratchTable : (scratchExtent s).Disjoint (tableExtent (tableBase s))
  stackTable : (stackExtent s).Disjoint (tableExtent (tableBase s))
  tableNonzero : tableBase s ≠ 0#64
  returnSafe : canonical (continuation s) = true

end Discv5.Model.NodeRemove.X86_64
