import ImportedProofs.Secp256k1LiftX.X86_64.Frame
import X86.Effects

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.Keccak256 (byteLength)

inductive CallSite where
  | encode | squareX | cube | radicand | candidate | squareY | decode | negate
  deriving DecidableEq

def CallSite.index : CallSite → Nat
  | .encode => 37
  | .squareX => 42
  | .cube => 47
  | .radicand => 52
  | .candidate => 57
  | .squareY => 62
  | .decode => 84
  | .negate => 97

def CallSite.startOffset : CallSite → Nat
  | .encode => 0x8b
  | .squareX => 0x9e
  | .cube => 0xb1
  | .radicand => 0xc6
  | .candidate => 0xdf
  | .squareY => 0xf8
  | .decode => 0x17b
  | .negate => 0x1d1

def CallSite.callOffset : CallSite → Nat
  | .encode => 0x99
  | .squareX => 0xac
  | .cube => 0xc1
  | .radicand => 0xda
  | .candidate => 0xf3
  | .squareY => 0x10a
  | .decode => 0x190
  | .negate => 0x1e6

def CallSite.targetOffset : CallSite → Nat
  | .radicand => 0x1280
  | .candidate => 0xde0
  | .negate => 0x12f0
  | _ => 0xec0

private def pointer (dest base : GPR) (disp : Val) (size : Nat) : Instr :=
  ⟨.lea .q dest { base := some base, disp := disp }, size⟩

private def constant (disp : Val) : Instr :=
  ⟨.lea .q .rdx { ripRel := true, disp := disp }, 7⟩

def CallSite.prepare (site : CallSite) : List Instr :=
  (match site with
  | .encode => [move .rdi .rbx, pointer .rsi .rsp 0#64 4, pointer .rdx .r15 72#64 4]
  | .squareX => [pointer .rdi .rsp 32#64 5, move .rsi .rbx, move .rdx .rbx]
  | .cube => [pointer .rdi .rsp 32#64 5, pointer .rsi .rsp 32#64 5, move .rdx .rbx]
  | .radicand => [pointer .rdi .rsp 32#64 5, pointer .rsi .rsp 32#64 5, constant 0x13b1#64]
  | .candidate => [pointer .rdi .rsp 64#64 5, pointer .rsi .rsp 32#64 5, constant 0x13d8#64]
  | .squareY => [pointer .rdi .rsp 96#64 5, pointer .rsi .rsp 64#64 5, pointer .rdx .rsp 64#64 5]
  | .decode => [pointer .rdi .rsp 96#64 5, pointer .rsi .rsp 64#64 5, pointer .rdx .rsp 128#64 8]
  | .negate => [pointer .rdi .rsp 64#64 5, pointer .rsi .rsp 160#64 8, pointer .rdx .rsp 64#64 5]) ++
    [move .rcx .r15]

def CallSite.displacement (site : CallSite) : Val :=
  BitVec.ofNat 64 (site.targetOffset - site.callOffset - 5)

def CallSite.op (site : CallSite) : Instr := ⟨.call (.rel site.displacement), 5⟩

def CallSite.code (site : CallSite) : List Instr := site.prepare ++ [site.op]

theorem CallSite.code_matches (site : CallSite) :
    ((instructions.drop site.index).take 5).mapM decodeChunk = some site.code ∧
      byteLength (instructions.take site.index) = site.startOffset ∧
      byteLength (instructions.take (site.index + 4)) = site.callOffset := by
  cases site <;> decide +kernel

def CallSite.pointers (site : CallSite) (s : Cpu) : Val × Val × Val :=
  let sp := s.regs.get .rsp
  let out := s.regs.get .rbx
  match site with
  | .encode => (out, sp, s.regs.get .r15 + 72#64)
  | .squareX => (sp + 32#64, out, out)
  | .cube => (sp + 32#64, sp + 32#64, out)
  | .radicand => (sp + 32#64, sp + 32#64, s.rip + 0x13c2#64)
  | .candidate => (sp + 64#64, sp + 32#64, s.rip + 0x13e9#64)
  | .squareY => (sp + 96#64, sp + 64#64, sp + 64#64)
  | .decode => (sp + 96#64, sp + 64#64, sp + 128#64)
  | .negate => (sp + 64#64, sp + 160#64, sp + 64#64)

structure Prepared (site : CallSite) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.callOffset - site.startOffset)
  destination : t.regs.get .rdi = (site.pointers s).1
  left : t.regs.get .rsi = (site.pointers s).2.1
  right : t.regs.get .rdx = (site.pointers s).2.2
  modulus : t.regs.get .rcx = s.regs.get .r15
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r15 = s.regs.get .r15
  memory : t.mem = s.mem
  live : t.ms = none

private theorem pointer_effect (s : Cpu) (live : s.ms = none) (dest base : GPR)
    (disp : Val) (size : Nat) :
    step (pointer dest base disp size) s =
      { s with regs := s.regs.set dest (s.regs.get base + disp)
               rip := s.rip + BitVec.ofNat 64 size } := by
  rw [pointer, step_lea .q dest _ live (by rfl)]
  simp [live, Value.writeView_q, Ea.offset]

private theorem constant_effect (s : Cpu) (live : s.ms = none) (disp : Val) :
    step (constant disp) s =
      { s with regs := s.regs.set .rdx (s.rip + (7#64 + disp)), rip := s.rip + 7#64 } := by
  rw [constant, step_lea .q .rdx _ live (by rfl)]
  simp [live, Value.writeView_q, Ea.offset, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 12000 in
theorem CallSite.prepare_effect (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared site s (execute site.prepare s) := by
  cases site <;> constructor <;> simp (config := {decide := true})
    [CallSite.prepare, CallSite.pointers, CallSite.startOffset, CallSite.callOffset, execute, move_effect,
      pointer_effect, constant_effect, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 12000 in
theorem CallSite.prepare_keeps_tag (site : CallSite) (s : Cpu) (live : s.ms = none) :
    (execute site.prepare s).regs.get .r12 = s.regs.get .r12 := by
  cases site <;> simp (config := {decide := true})
    [CallSite.prepare, execute, move_effect, pointer_effect, constant_effect, live, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q,
      Regs.get_set_ne, Regs.get_set_same]

theorem CallSite.call_effect (site : CallSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.callOffset)
    (valid : canonical (base + BitVec.ofNat 64 site.targetOffset) = true) :
    step site.op s =
      { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
               mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64)
                 (base + BitVec.ofNat 64 (site.callOffset + 5))
               rip := base + BitVec.ofNat 64 site.targetOffset } := by
  have target : s.rip + 5#64 + site.displacement = base + BitVec.ofNat 64 site.targetOffset := by
    cases site <;> rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have canonicalTarget : canonical (s.rip + 5#64 + site.displacement) = true := target ▸ valid
  rw [CallSite.op, step_call_rel _ live canonicalTarget, target, pc, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end Discv5.Imported.Secp256k1LiftX.X86_64
