import X86.Semantics
import Models.Discv5StoreBEImage

namespace Discv5.StoreBE.X86_64

open X86

/-- Long-mode forms in this leaf. The fixed byte patterns specify the
ModRM/SIB register fields. The signed immediates and branch offsets come
from the source byte stream. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8d :: 0x0c :: 0xd5 :: b0 :: b1 :: b2 :: b3 :: _ =>
    let displacement := (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec).signExtend 64
    some ⟨.lea .q .rcx { index := some .rdx, scale := .s8, disp := displacement }, 8⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ =>
    some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x74 :: displacement :: _ =>
    some ⟨.jcc .e (displacement.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x83 :: 0xe9 :: value :: _ =>
    some ⟨.bin .sub .q (.reg .rcx) (.imm (value.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x89 :: 0xf0 :: _ =>
    some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | 0x48 :: 0xd3 :: 0xe8 :: _ =>
    some ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
  | 0x88 :: 0x07 :: _ =>
    some ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc7 :: _ =>
    some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0xeb :: displacement :: _ =>
    some ⟨.jmp (.rel (displacement.toBitVec.signExtend 64)), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.lea .q .rcx { index := some .rdx, scale := .s8 }, 8⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .e 17, 2⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩,
   ⟨.shift .shr .q (.reg .rax) .cl, 3⟩,
   ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.jmp (.rel (-22)), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 8, 11, 13, 17, 20, 23, 25, 28, 30]

theorem image_decode :
    offsets.map (fun offset => decode (Image.x86_64.toList.drop offset)) = instructions.map some := by
  decide +kernel

def imageBytes : List UInt8 := Image.x86_64.toList

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range imageBytes.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

/-- The caller/loader provides the linked symbol's 31 instruction bytes. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop := memoryImage base memory = imageBytes

/-- A restricted decoder, fed from live machine memory at the current RIP. -/
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

/-- Instruction-fetch address and architecturally accessed data addresses. -/
structure Observation where
  fetch : Val
  width : Nat
  read : Option (Val × Nat) := none
  write : Option Val := none
  leaf : Bool
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .mov .b (.mem { base := some .rdi, .. }) (.reg .rax) =>
    ⟨s.rip, i.len, none, some s.regs.rdi, instructions.any (fun candidate => decide (i = candidate))⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none, instructions.any (fun candidate => decide (i = candidate))⟩
  | _ => ⟨s.rip, i.len, none, none, instructions.any (fun candidate => decide (i = candidate))⟩

inductive Retires (base : Val) : List Observation → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Retires base [] s s
  | next {s final : Cpu} {inst : Instr} {trace : List Observation} :
      s.ms = none → fetch base s = some inst → Retires base trace (step inst s) final →
      Retires base (observe s inst :: trace) s final

def neutral (base : Val) (offset width : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 offset, width, none, none, true⟩

def roundTrace (base pointer : Val) : List Observation :=
  [neutral base 8 3, neutral base 11 2, neutral base 13 4, neutral base 17 3, neutral base 20 3,
    ⟨base + 23#64, 2, none, some pointer, true⟩, neutral base 25 3, neutral base 28 2]

def exitTrace (base stack : Val) : List Observation :=
  [neutral base 8 3, neutral base 11 2, ⟨base + 30#64, 1, some (stack, 8), none, true⟩]

def loopTrace (base stack : Val) : Nat → Val → List Observation
  | 0, _ => exitTrace base stack
  | n + 1, ptr => roundTrace base ptr ++ loopTrace base stack n (ptr + 1#64)

def publicTrace (base stack : Val) (n : Nat) (ptr : Val) : List Observation :=
  neutral base 0 8 :: loopTrace base stack n ptr

def writeBytes (memory : Mem) (pointer : Val) : List (BitVec 8) → Mem
  | [] => memory
  | b :: bs => writeBytes (memory.write pointer b) (pointer + 1#64) bs

/-- The output footprint is disjoint from the exact code and the eight-byte return slot.
Validity, write grants, and canonical data placement are caller obligations outside
the pinned x86 model's total-memory interface. -/
structure Separation (base stack pointer : Val) (n : Nat) : Prop where
  code : ∀ i, i < n → ∀ j, j < 31 →
    base + BitVec.ofNat 64 j ≠ pointer + BitVec.ofNat 64 i
  returnSlot : ∀ i, i < n → ∀ j, j < 8 →
    stack + BitVec.ofNat 64 j ≠ pointer + BitVec.ofNat 64 i

/-- All general-purpose registers except the three scratch registers and RSP.
The return operation advances RSP exactly once. -/
def keptRegs (r : Regs) : Regs := { r with rax := 0, rcx := 0, rdi := 0, rsp := 0 }

/-- Non-GPR architecture kept across the call, plus the pinned model's
undefined-flag oracle stream. Its consumption cursor may advance. -/
def keptExtras (s : Cpu) :=
  (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df, s.oracle.bits)

/-- Byte reads ignore order differences in the model's association list for disjoint stores. -/
def ReadEq (left right : Mem) : Prop := ∀ a, left.read a = right.read a

/-- A logical single-byte peer write. The upstream total-memory model stores
writes in chronological order, so equivalence of two interleavings is
pointwise over readable bytes. -/
def RelatedPatch (original patched : Cpu) (a : Val) (b : BitVec 8) : Prop :=
  patched = { original with mem := patched.mem } ∧ ReadEq patched.mem (original.mem.write a b)

end Discv5.StoreBE.X86_64
