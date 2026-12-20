import ImportedProofs.Secp256k1Sign.RecordWindowX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X86_64 (byteView)
open Discv5.RLPBytes.X86_64 (continuation)
open Discv5.Baseline (Address)

set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

def args (part : Part) : List Instr :=
  [move .rdi .rax,
   ⟨.lea .q .rsi (fromReg .r13 (BitVec.ofNat 64 part.offset)),4⟩,
   ⟨.movx .zero .d .b .rdx (.mem (fromReg .r13 (BitVec.ofNat 64 part.metadata))),5⟩]

def argsOffset : Part → Nat
  | .key => 56
  | .value => 73

theorem args_decode (l : LinkLayout) (part : Part) :
    [argsOffset part, argsOffset part + 3, argsOffset part + 7].map (decodeAt l) =
      (args part).map some ∧ argsOffset part + 12 = site part.edge := by
  cases part <;> cases l <;> decide +kernel

private theorem mov_length (s : Cpu) (off : Val) (live : s.ms = none) :
    step ⟨.movx .zero .d .b .rdx (.mem (fromReg .r13 off)),5⟩ s =
      { s with
        regs := s.regs.set .rdx ((s.mem.read (s.regs.r13 + off)).zeroExtend 64)
        rip := s.rip + 5#64 } := by
  rw [step_movx_memsrc .zero .d .b _ _ live rfl]
  have read : ∀ a, s.mem.readSize .b a = (s.mem.read a).zeroExtend 64 := by
    intro a
    simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.zeroExtend]
  have widen (b : BitVec 8) (x : Val) :
      Value.writeView .d x (Value.zext .b (b.zeroExtend 64)) = b.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Value.writeView, Value.zext, Value.trunc, BitVec.toNat_and, BitVec.zeroExtend,
      BitVec.toNat_setWidth]
    change ((b.toNat % 2 ^ 64) &&& (2 ^ 8 - 1)) &&& (2 ^ 32 - 1) = b.toNat % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),Nat.and_two_pow_sub_one_of_lt_two_pow b.isLt,
      Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : b.toNat < 2 ^ 32)]
  simp [Ea.addr, Ea.offset, Regs.get, fromReg, Cpu.readMem, read, widen]

structure FieldArgs (part : Part) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 12#64
  live : t.ms = none
  memory : t.mem = s.mem
  stack : t.regs.rsp = s.regs.rsp
  state : t.regs.rbx = s.regs.rbx
  index : t.regs.r12 = s.regs.r12
  slot : t.regs.r13 = s.regs.r13
  pointer : t.regs.rdi = s.regs.rax
  source : t.regs.rsi = part.dataAddress s.regs.r13
  size : t.regs.rdx = (s.mem.read (part.sizeAddress s.regs.r13)).zeroExtend 64

theorem field_args (part : Part) (s : Cpu) (live : s.ms = none) :
    FieldArgs part s (execute (args part) s) := by
  simp only [args, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rax live, step_lea .q .rsi _ (by exact live) rfl,
    mov_length _ _ (by exact live)]
  constructor <;> simp [live,Regs.set,Regs.get,Part.dataAddress,Part.sizeAddress,
    Ea.offset,fromReg,Value.writeView,BitVec.add_assoc]

end Discv5.RecordBuild.X86_64
