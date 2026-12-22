import ImportedProofs.Secp256k1Sign.DatagramControl
import ImportedProofs.Secp256k1Sign.DatagramCallX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .entry => 0
  | .family => 38
  | .clear => 45
  | .packet => 61
  | .decode => 109
  | .status => 132
  | .message => 137
  | .afterMessage => 188
  | .challenge => 190
  | .afterChallenge => 201
  | .exit => 208
  | .call e => site e

def block (l : LinkLayout) : Block → List Instr
  | .entry => [⟨.push .q (.reg .rbx),1⟩,
     ⟨.push .q (.reg .rbp),1⟩,
     ⟨.push .q (.reg .r12),2⟩,
     ⟨.push .q (.reg .r13),2⟩,
     ⟨.push .q (.reg .r14),2⟩,
     ⟨.push .q (.reg .r15),2⟩,
     ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩,
     ⟨.mov .q (.reg .r15) (.reg .rdi),3⟩,
     ⟨.mov .q (.reg .rbx) (.reg .rsi),3⟩,
     ⟨.lea .q .rdi (fromReg .r15 32),4⟩,
     ⟨.lea .q .rsi (fromReg .rbx 16),4⟩,
     ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
  | .family => [⟨.bin .cmp .q (.mem (fromReg .r15 40)) (.imm 4),5⟩,⟨.jcc .ne 16,2⟩]
  | .clear => [⟨.mov .d (.mem (fromReg .r15 52)) (.imm 0),8⟩,
     ⟨.mov .q (.mem (fromReg .r15 56)) (.imm 0),8⟩]
  | .packet => [⟨.lea .q .rbp (fromReg .r15 8080),7⟩,
     ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 48)),4⟩,
     ⟨.mov .q (.mem (fromReg .rbp 16)) (.reg .rax),4⟩,
     ⟨.mov .q (.mem (fromReg .rbp 0)) (.imm 1304),8⟩,
     ⟨.mov .q (.mem (fromReg .rbp 8)) (.imm 24),8⟩,
     ⟨.lea .q .rdi (fromReg .rbp 24),4⟩,
     ⟨.lea .q .rsi (fromReg .rbx 56),4⟩,
     ⟨.mov .q (.reg .rdx) (.mem (fromReg .rbx 48)),4⟩]
  | .decode => [⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,
     ⟨.mov .q (.reg .rsi) (.mem (fromReg .r15 8)),4⟩,
     ⟨.bin .add .q (.reg .rsi) (.imm 72),4⟩,
     ⟨.lea .q .rdx (fromReg .r15 136),7⟩]
  | .status => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 71,2⟩]
  | .message => [⟨.lea .q .rax (fromReg .r15 5472),7⟩,
     ⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,
     ⟨.mov .q (.mem (fromReg .rax 0)) (.imm 1304),7⟩,
     ⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,
     ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 168)),7⟩,
     ⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,
     ⟨.bin .cmp .q (.reg .rax) (.imm 0),4⟩,
     ⟨.jcc .ne 7,2⟩]
  | .afterMessage => [⟨.jmp (.rel 18),2⟩]
  | .challenge => [⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩,⟨.jcc .ne 7,2⟩]
  | .afterChallenge => [⟨.jmp (.rel 5),2⟩]
  | .exit => [⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩,
     ⟨.pop .q (.reg .r15),2⟩,
     ⟨.pop .q (.reg .r14),2⟩,
     ⟨.pop .q (.reg .r13),2⟩,
     ⟨.pop .q (.reg .r12),2⟩,
     ⟨.pop .q (.reg .rbp),1⟩,
     ⟨.pop .q (.reg .rbx),1⟩,
     ⟨.ret,1⟩]
  | .call e => [branch l e]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 56 := by
  rcases r with ⟨v, _ | h⟩
  · cases l <;> cases v <;> decide +kernel
  · cases l <;> cases v <;> cases h <;> decide +kernel

def atOffsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: rest => (off,i) :: atOffsets (off + i.len) rest

def located (l : LinkLayout) (b : Block) := atOffsets (offset b) (block l b)

theorem layout_exact (l : LinkLayout) :
    (order.flatMap (located l)).map Prod.fst = offsets := by
  cases l <;> decide +kernel

theorem block_decoded (l : LinkLayout) (b : Block) :
    ∀ pair ∈ located l b, decodeAt l pair.1 = some pair.2 := by
  have all : (order.flatMap (located l)).all
      (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro pair member
  exact of_decide_eq_true (List.all_eq_true.mp all pair (List.mem_flatMap.mpr ⟨b,all_blocks b,member⟩))

end Discv5.OnDatagram.X86_64
