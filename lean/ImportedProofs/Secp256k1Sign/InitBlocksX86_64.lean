import ImportedProofs.Secp256k1Sign.InitControl
import ImportedProofs.Secp256k1Sign.InitCallX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .args .stage => 0
  | .args .publicKey => 41
  | .args .secret => 67
  | .args .decompress => 83
  | .args .hash => 94
  | .args .reseed => 116
  | .args .identity => 216
  | .args .publicEntry => 267
  | .args .endpoint => 297
  | .args .build => 309
  | .args .publish => 322
  | .args .clear => 338
  | .checkKey => 53
  | .rejectKey => 57
  | .checkBuild => 317
  | .ok => 351
  | .exit => 353
  | .call c => site c

def prepare : List Instr :=
  [⟨.push .q (.reg .rbx),1⟩,
   ⟨.push .q (.reg .rbp),1⟩,
   ⟨.push .q (.reg .r12),2⟩,
   ⟨.push .q (.reg .r13),2⟩,
   ⟨.push .q (.reg .r14),2⟩,
   ⟨.push .q (.reg .r15),2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 2168),7⟩,
   move .rbx .rdi,
   move .r12 .rsi,
   ⟨.lea .q .rbp (fromReg .rsp 64),5⟩,
   move .rdi .rbp,
   ⟨.mov .d (.reg .rsi) (.imm 2096),5⟩]
def keyArgs : List Instr :=
  [move .rdi .rbx,
   ⟨.lea .q .rsi (fromReg .rbp 32),4⟩]
def copyArgs : List Instr :=
  [move .rdi .rbp,
   move .rsi .rbx,
   ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
def decompressArgs : List Instr :=
  [move .rdi .rax,
   move .rsi .rsp]
def hashArgs : List Instr :=
  [move .rdi .rsp,
   ⟨.mov .d (.reg .rsi) (.imm 64),5⟩,
   ⟨.lea .q .rdx (fromReg .rbp 72),4⟩,
   ⟨.mov .d (.reg .rcx) (.imm 1),5⟩]
def limits : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 32)),4⟩,
   ⟨.mov .q (.mem (fromReg .rbp 104)) (.reg .rax),4⟩,
   ⟨.lea .q .rdi (fromReg .rbp 2056),7⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 112)),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 0)) (.reg .rax),3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 120)),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 8)) (.reg .rax),4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 128)),7⟩,
   ⟨.mov .d (.reg .rcx) (.imm 32),5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩,
   ⟨.cmov .a .q .rax (.reg .rcx),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 16)) (.reg .rax),4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 136)),7⟩,
   ⟨.mov .d (.reg .rcx) (.imm 128),5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩,
   ⟨.cmov .a .q .rax (.reg .rcx),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 24)) (.reg .rax),4⟩,
   ⟨.bin .cmp .q (.mem (fromReg .rbx 144)) (.imm 0),8⟩,
   ⟨.setcc .ne (.mem (fromReg .rdi 32)),4⟩,
   move .rdi .rbp,
   ⟨.lea .q .rsi (fromReg .rbx 40),4⟩]
def timers : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 72)),4⟩,
   ⟨.mov .q (.mem (fromReg .rbp 152)) (.reg .rax),7⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1000),6⟩,
   ⟨.mov .q (.mem (fromReg .rbp 160)) (.reg .rax),7⟩]
def identityArgs : List Instr :=
  [move .rdi .rbp,
   ⟨.lea .q .rsi {ripRel := true, disp := -4202},7⟩,
   ⟨.mov .d (.reg .rdx) (.imm 2),5⟩,
   ⟨.lea .q .rcx (fromReg .rsi 2),4⟩,
   ⟨.mov .d (.reg .r8) (.reg .rdx),3⟩]
def publicArgs : List Instr :=
  [move .rdi .rbp,
   ⟨.lea .q .rsi {ripRel := true, disp := -4205},7⟩,
   ⟨.mov .d (.reg .rdx) (.imm 9),5⟩,
   ⟨.lea .q .rcx (fromReg .rbp 32),4⟩,
   ⟨.mov .d (.reg .r8) (.imm 33),6⟩]
def endpointArgs : List Instr :=
  [move .rdi .rbp,
   ⟨.lea .q .rsi (fromReg .rbx 80),4⟩]
def buildArgs : List Instr :=
  [move .rdi .rbp]
def publishArgs : List Instr :=
  [move .rdi .r12,
   move .rsi .rbp,
   ⟨.mov .d (.reg .rdx) (.imm 2096),5⟩]
def clearArgs : List Instr :=
  [move .rdi .rax,
   ⟨.mov .d (.reg .rsi) (.imm 243296),5⟩]
def keyTest : List Instr :=
  [⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩,
   ⟨.jcc .e 10,2⟩]
def rejection : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 2),5⟩,
   ⟨.jmp (.rel 286),5⟩]
def status : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
   ⟨.jcc .ne 31,2⟩]
def ok : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
def leave : List Instr :=
  [⟨.bin .add .q (.reg .rsp) (.imm 2168),7⟩,
   ⟨.pop .q (.reg .r15),2⟩,
   ⟨.pop .q (.reg .r14),2⟩,
   ⟨.pop .q (.reg .r13),2⟩,
   ⟨.pop .q (.reg .r12),2⟩,
   ⟨.pop .q (.reg .rbp),1⟩,
   ⟨.pop .q (.reg .rbx),1⟩,
   ⟨.ret,1⟩]

def block (l : LinkLayout) : Block → List Instr
  | .args .stage => prepare
  | .args .publicKey => keyArgs
  | .args .secret => copyArgs
  | .args .decompress => decompressArgs
  | .args .hash => hashArgs
  | .args .reseed => limits
  | .args .identity => timers ++ identityArgs
  | .args .publicEntry => publicArgs
  | .args .endpoint => endpointArgs
  | .args .build => buildArgs
  | .args .publish => publishArgs
  | .args .clear => clearArgs
  | .checkKey => keyTest
  | .rejectKey => rejection
  | .checkBuild => status
  | .ok => ok
  | .exit => leave
  | .call c => [branch l c]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 93 := by
  cases l <;> cases r <;> decide +kernel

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

end Discv5.Init.X86_64
