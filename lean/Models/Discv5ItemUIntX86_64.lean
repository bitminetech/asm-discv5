import X86.Semantics
import Models.Discv5ItemUIntImage
import Models.Discv5CopyX86_64
import Reference.Discv5ItemUInt
import Proofs.Baseline

namespace Discv5.ItemUInt.X86_64

open X86 Discv5.Baseline

private def imm (byte : UInt8) : Address := byte.toBitVec.signExtend 64
private def disp (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64
private def mem (r : GPR) (offset : Address := 0) : Operand := .mem {base := some r, disp := offset}
private def inputEa (off : Address) : Ea := {base := some .rdi, index := some .r8, scale := .s1, disp := off}

def decode : List UInt8 → Option Instr
  | 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (imm d), 2⟩
  | 0x48 :: 0x83 :: 0x3e :: d :: _ => some ⟨.bin .cmp .q (mem .rsi) (.imm (imm d)), 4⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (imm d), 2⟩
  | 0x48 :: 0x8b :: 0x4e :: d :: _ => some ⟨.mov .q (.reg .rcx) (mem .rsi (imm d)), 4⟩
  | 0x48 :: 0x83 :: 0xf9 :: d :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.imm (imm d)), 4⟩
  | 0x77 :: d :: _ => some ⟨.jcc .a (imm d), 2⟩
  | 0x4c :: 0x8b :: 0x46 :: d :: _ => some ⟨.mov .q (.reg .r8) (mem .rsi (imm d)), 4⟩
  | 0x4e :: 0x8d :: 0x84 :: 0x07 :: a :: b :: c :: d :: _ => some ⟨.lea .q .r8 (inputEa (disp a b c d)), 8⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x41 :: 0x80 :: 0x38 :: d :: _ => some ⟨.bin .cmp .b (mem .r8) (.imm (d.toBitVec.zeroExtend 64)), 4⟩
  | 0x48 :: 0xc1 :: 0xe0 :: d :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 d.toBitVec), 4⟩
  | 0x45 :: 0x0f :: 0xb6 :: 0x08 :: _ => some ⟨.movx .zero .d .b .r9 (mem .r8), 4⟩
  | 0x4c :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩
  | 0x49 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .r8), 3⟩
  | 0x48 :: 0xff :: 0xc9 :: _ => some ⟨.un .dec .q (.reg .rcx), 3⟩
  | 0xba :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rdx) (.imm (disp a b c d)), 5⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩,
   ⟨.jcc .e 63, 2⟩,
   ⟨.bin .cmp .q (mem .rsi) (.imm 1), 4⟩,
   ⟨.jcc .ne 57, 2⟩,
   ⟨.mov .q (.reg .rcx) (mem .rsi 16), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.jcc .a 47, 2⟩,
   ⟨.mov .q (.reg .r8) (mem .rsi 8), 4⟩,
   ⟨.lea .q .r8 (inputEa 9408), 8⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .e 25, 2⟩,
   ⟨.bin .cmp .b (mem .r8) (.imm 0), 4⟩,
   ⟨.jcc .e 24, 2⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 8), 4⟩,
   ⟨.movx .zero .d .b .r9 (mem .r8), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.un .inc .q (.reg .r8), 3⟩,
   ⟨.un .dec .q (.reg .rcx), 3⟩,
   ⟨.jcc .ne (-19), 2⟩,
   ⟨.mov .d (.reg .rdx) (.imm 1), 5⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0,2,4,7,9,13,15,19,23,25,29,37,40,42,46,48,52,56,59,62,65,67,72]
def byteImage : List UInt8 := Image.x86_64Bytes.map UInt8.ofBitVec

theorem decoded_image :
    offsets.map (fun offset => decode (byteImage.drop offset)) = instructions.map some := by decide +kernel

def memoryImage (base : Address) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (memory : Mem) : Prop := memoryImage base memory = byteImage

def fetch (base : Address) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev item (s : Cpu) := s.regs.rsi
abbrev scratch (s : Cpu) := s.regs.rdi
abbrev kind (s : Cpu) := s.mem.readN (item s) 8
abbrev length (s : Cpu) := s.mem.readN (item s + 16#64) 8
abbrev payloadOffset (s : Cpu) := s.mem.readN (item s + 8#64) 8
def payloadAddress (s : Cpu) : Address := scratch s + 9408#64 + payloadOffset s
abbrev payload (s : Cpu) := Discv5.Copy.X86_64.readBytes s.mem (payloadAddress s) (length s).toNat
def result (s : Cpu) : Option (BitVec 64) :=
  reference (if item s = 0#64 then none else some ⟨kind s,length s,payload s⟩)
def continuation (s : Cpu) : Address := s.mem.readN s.regs.rsp 8
def code (s : Cpu) : Region := ⟨s.rip,73⟩
def descriptor (s : Cpu) : Region := ⟨item s,24⟩
def dataRegion (s : Cpu) : Region := ⟨payloadAddress s,(length s).toNat⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp,8⟩
def parsedBytes (s : Cpu) : Prop := item s ≠ 0#64 ∧ kind s = 1#64 ∧ (length s).toNat ≤ 8

structure Access where
  ip : Address
  width : Nat
  read : Option (Address × Nat)
  deriving DecidableEq

def observe (i : Instr) (s : Cpu) : Access :=
  let atAddr (ea : Ea) := ea.addr s (s.rip + BitVec.ofNat 64 i.len)
  ⟨s.rip,i.len, match i.op with
    | .bin .cmp width (.mem ea) _ | .mov width _ (.mem ea) => some (atAddr ea,width.bytes)
    | .movx .zero .d .b _ (.mem ea) => some (atAddr ea,1)
    | .ret => some (s.regs.rsp,8)
    | _ => none⟩

def keptRegs (g : Regs) : Regs := {g with rax := 0,rcx := 0,rdx := 0,r8 := 0,r9 := 0,rsp := 0}
def protectedState (s : Cpu) : Cpu :=
  {s with regs := keptRegs s.regs, rip := 0,flags := {df := s.flags.df},oracle := .zero}

inductive Retires (base : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Retires base s [] s
  | next {s t final : Cpu} {tail : List Access} (i : Instr)
      (live : s.ms = none) (fetched : fetch base s = some i) (member : i ∈ instructions)
      (step : step i s = t) (frame : protectedState s = protectedState t)
      (rest : Retires base t tail final) : Retires base s (observe i s :: tail) final

def plain (b : Address) (off width : Nat) : Access := ⟨b + BitVec.ofNat 64 off,width,none⟩
def read (b : Address) (off width : Nat) (a : Address) (count : Nat) : Access :=
  ⟨b + BitVec.ofNat 64 off,width,some (a,count)⟩
def returned (b p : Address) : Access := read b 72 1 p 8
def loopTrace (base : Address) (stack : Address) : Nat → Address → List Access
  | 0,_ => [plain base 67 5,returned base stack]
  | n+1,p =>
    [plain base 48 4,read base 52 4 p 1,plain base 56 3,plain base 59 3,plain base 62 3,plain base 65 2] ++
      loopTrace base stack n (p + 1#64)

def callTrace (s : Cpu) : List Access :=
  let b := s.rip
  let ret := returned b s.regs.rsp
  [plain b 0 2,plain b 2 2,plain b 4 3,plain b 7 2] ++
    if item s = 0#64 then [ret]
    else [read b 9 4 (item s) 8,plain b 13 2] ++
      if kind s ≠ 1#64 then [ret]
      else [read b 15 4 (item s + 16#64) 8,plain b 19 4,plain b 23 2] ++
        if 8 < (length s).toNat then [ret]
        else [read b 25 4 (item s + 8#64) 8,plain b 29 8,plain b 37 3,plain b 40 2] ++
          if length s = 0#64 then [plain b 67 5,ret]
          else [read b 42 4 (payloadAddress s) 1,plain b 46 2] ++
            if s.mem.read (payloadAddress s) = 0#8 then [ret]
            else loopTrace b s.regs.rsp (length s).toNat (payloadAddress s)

end Discv5.ItemUInt.X86_64
