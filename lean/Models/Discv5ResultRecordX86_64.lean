import X86.Semantics
import Models.Discv5ResultRecordImage
import Proofs.Baseline
import Reference.Discv5ResultRecord

namespace Discv5.Model.ResultRecord.X86_64

open X86 Discv5.Baseline

def mem (base : GPR) (offset : Val) : Operand := .mem {base := some base, disp := offset}

/-- The local long-mode forms in the linked leaf. All consumed bytes are
checked by the decoder, including ModR/M, REX and immediate encodings. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x75 :: delta :: _ => some ⟨.jcc .ne (delta.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x8b :: 0x4f :: 0x08 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rdi 8), 4⟩
  | 0x48 :: 0x8b :: 0x91 :: 0xb8 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rdx) (mem .rcx 184), 7⟩
  | 0x48 :: 0x8d :: 0x81 :: 0xc0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .rax {base := some .rcx, disp := 192}, 7⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x8d :: 0x86 :: 0x90 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .rax {base := some .rsi, disp := 144}, 7⟩
  | 0x48 :: 0x8b :: 0x96 :: 0x88 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rdx) (mem .rsi 136), 7⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩,
   ⟨.jcc .ne 19, 2⟩,
   ⟨.mov .q (.reg .rcx) (mem .rdi 8), 4⟩,
   ⟨.mov .q (.reg .rdx) (mem .rcx 184), 7⟩,
   ⟨.lea .q .rax {base := some .rcx, disp := 192}, 7⟩,
   ⟨.ret, 1⟩,
   ⟨.lea .q .rax {base := some .rsi, disp := 144}, 7⟩,
   ⟨.mov .q (.reg .rdx) (mem .rsi 136), 7⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 5, 9, 16, 23, 24, 31, 38]

theorem decode_image :
    offsets.map (fun offset => decode (Image.x86_64Bytes.drop offset)) =
      instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64Bytes.length] := by
  decide +kernel

def siteAt (off : Nat) : Option (Fin 9) :=
  (List.finRange 9).find? (fun site => offsets[site.val]! == off)

def instructionAt (site : Fin 9) : Instr := instructions[site.val]!
def sitePC (base : Address) (site : Fin 9) : Address := base + BitVec.ofNat 64 offsets[site.val]!

def codeBytes (m : Mem) (address : Address) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (m.read (address + BitVec.ofNat 64 i)))

def siteBytes (site : Fin 9) : List UInt8 :=
  (Image.x86_64Bytes.drop offsets[site.val]!).take (instructionAt site).len

def ImageLoaded (base : Address) (m : Mem) : Prop :=
  ∀ site, codeBytes m (sitePC base site) (instructionAt site).len = siteBytes site

def fetch (base : Address) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip (instructionAt site).len)

inductive DataRead where
  | input (address : Address) (size : Nat)
  | returnWord (address : Address)
  deriving DecidableEq

abbrev Observation := Address × Option DataRead

def observe (instruction : Instr) (s : Cpu) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  (s.rip, match instruction.op with
    | .mov .q (.reg _) (.mem ea) => some (.input (ea.addr s next) 8)
    | .ret => some (.returnWord s.regs.rsp)
    | _ => none)

def keptRegs (r : Regs) : Regs := { r with rax := 0, rcx := 0, rdx := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with
    regs := keptRegs s.regs
    rip := 0
    flags := { df := s.flags.df }
    oracle := { s.oracle with cursor := 0 } }

def Preserves (s next : Cpu) : Prop := protectedState next = protectedState s

inductive Replay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {tail : List Observation} (site : Fin 9)
      (here : s.rip = sitePC base site) (live : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (rest : Replay base (step (instructionAt site) s) tail final) :
    Replay base s (observe (instructionAt site) s :: tail) final

open Discv5.Reference.ResultRecord

def scratch (s : Cpu) : Address := s.regs.rdi
def selected (s : Cpu) : Address := s.regs.rsi
def stack (s : Cpu) : Address := s.regs.rsp
def stateBase (s : Cpu) : Address := s.mem.readSize .q (scratch s + 8#64)
def link (s : Cpu) : Address := s.mem.readSize .q (stack s)

def outcome (s : Cpu) : Address × Address := access (s.mem.readSize .q) (scratch s) (selected s)

def callTrace (s : Cpu) : List Observation :=
  [(sitePC s.rip 0, none), (sitePC s.rip 1, none)] ++
    (if selected s = 0#64 then
      [(sitePC s.rip 2, some (.input (scratch s + 8#64) 8)),
       (sitePC s.rip 3, some (.input (stateBase s + 184#64) 8)),
       (sitePC s.rip 4, none), (sitePC s.rip 5, some (.returnWord (stack s)))]
    else [(sitePC s.rip 6, none), (sitePC s.rip 7, some (.input (selected s + 136#64) 8)),
          (sitePC s.rip 8, some (.returnWord (stack s)))])

end Discv5.Model.ResultRecord.X86_64
