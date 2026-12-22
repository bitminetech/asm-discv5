import ImportedProofs.Secp256k1Sign.WhoControl
import ImportedProofs.Secp256k1Sign.WhoCallX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .args .findRequest => 0
  | .test .found => 29
  | .test .pending => 38
  | .args .drawKey => 51
  | .args .publicKey => 82
  | .test .key => 101
  | .args .copyLocal => 110
  | .args .copyRemote => 131
  | .args .derive => 147
  | .test .derived => 180
  | .args .sign => 189
  | .test .signed => 222
  | .args .copyPoint => 231
  | .args .install => 256
  | .args .drawIV => 282
  | .args .copyId => 319
  | .args .storeCounter => 338
  | .args .drawTail => 358
  | .test .attach => 376
  | .args .copyRecord => 420
  | .args .message => 455
  | .args .encode => 466
  | .test .encoded => 525
  | .args .send => 530
  | .args .copyNonce => 542
  | .args .resend => 561
  | .exit => 593
  | .call e => site e

def block (l : LinkLayout) : Block → List Instr
  | .args .findRequest =>
    [⟨.push .q (.reg .rbx),1⟩,
     ⟨.push .q (.reg .rbp),1⟩,
     ⟨.push .q (.reg .r12),2⟩,
     ⟨.push .q (.reg .r13),2⟩,
     ⟨.push .q (.reg .r14),2⟩,
     ⟨.push .q (.reg .r15),2⟩,
     ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩,
     ⟨.mov .q (.reg .r15) (.reg .rdi),3⟩,
     ⟨.lea .q .rsi (fromReg .r15 152),7⟩]
  | .test .found =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
     ⟨.jcc .e 555,6⟩]
  | .test .pending =>
    [⟨.mov .q (.reg .rbx) (.reg .rax),3⟩,
     ⟨.bin .cmp .b (.mem (fromReg .rbx 124)) (.imm 1),4⟩,
     ⟨.jcc .ne 542,6⟩]
  | .args .drawKey =>
    [⟨.mov .q (.reg .rbp) (.mem (fromReg .r15 8)),4⟩,
     ⟨.lea .q .r14 (fromReg .r15 688),7⟩,
     ⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,
     ⟨.lea .q .rsi (fromReg .r15 13096),7⟩,
     ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
  | .args .publicKey =>
    [⟨.lea .q .rdi (fromReg .r15 13096),7⟩,
     ⟨.lea .q .rsi (fromReg .r15 13128),7⟩]
  | .test .key =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
     ⟨.jcc .ne 483,6⟩]
  | .args .copyLocal =>
    [⟨.lea .q .rdi (fromReg .r15 11016),7⟩,
     ⟨.lea .q .rsi (fromReg .rbp 72),4⟩,
     ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
  | .args .copyRemote =>
    [⟨.mov .q (.reg .rdi) (.reg .rax),3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩,
     ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
  | .args .derive =>
    [⟨.lea .q .rdi (fromReg .r15 13096),7⟩,
     ⟨.lea .q .rsi (fromReg .rbx 32),4⟩,
     ⟨.mov .q (.reg .rdx) (.reg .r14),3⟩,
     ⟨.lea .q .rcx (fromReg .r15 11016),7⟩,
     ⟨.lea .q .r8 (fromReg .r15 13064),7⟩]
  | .test .derived =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
     ⟨.jcc .ne 404,6⟩]
  | .args .sign =>
    [⟨.lea .q .r12 (fromReg .r15 1200),7⟩,
     ⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .r14),3⟩,
     ⟨.lea .q .rdx (fromReg .r15 13128),7⟩,
     ⟨.mov .q (.reg .rcx) (.reg .rbx),3⟩,
     ⟨.lea .q .r8 (fromReg .r12 96),5⟩]
  | .test .signed =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
     ⟨.jcc .ne 362,6⟩]
  | .args .copyPoint =>
    [⟨.lea .q .rdi (fromReg .r12 160),8⟩,
     ⟨.lea .q .rsi (fromReg .r15 13128),7⟩,
     ⟨.mov .d (.reg .rdx) (.imm 33),5⟩]
  | .args .install =>
    [⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩,
     ⟨.lea .q .rdx (fromReg .rbx 72),4⟩,
     ⟨.lea .q .rcx (fromReg .r15 13064),7⟩,
     ⟨.lea .q .r8 (fromReg .rcx 16),4⟩]
  | .args .drawIV =>
    [⟨.mov .q (.reg .r13) (.reg .rax),3⟩,
     ⟨.mov .q (.mem (fromReg .r13 104)) (.imm 1),8⟩,
     ⟨.mov .q (.mem (fromReg .r12 32)) (.imm 2),9⟩,
     ⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,
     ⟨.lea .q .rsi (fromReg .r12 0),4⟩,
     ⟨.mov .d (.reg .rdx) (.imm 16),5⟩]
  | .args .copyId =>
    [⟨.lea .q .rdi (fromReg .r12 40),5⟩,
     ⟨.lea .q .rsi (fromReg .rbp 72),4⟩,
     ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
  | .args .storeCounter =>
    [⟨.lea .q .rdi (fromReg .r12 16),5⟩,
     ⟨.mov .d (.reg .rsi) (.imm 1),5⟩,
     ⟨.mov .d (.reg .rdx) (.imm 4),5⟩]
  | .args .drawTail =>
    [⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,
     ⟨.lea .q .rsi (fromReg .r12 20),5⟩,
     ⟨.mov .d (.reg .rdx) (.imm 8),5⟩]
  | .test .attach =>
    [⟨.lea .q .rax (fromReg .r12 200),8⟩,
     ⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,
     ⟨.mov .q (.mem (fromReg .rax 0)) (.imm 324),7⟩,
     ⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,
     ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 224)),7⟩,
     ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rbp 104)),4⟩,
     ⟨.jcc .ae 35,2⟩]
  | .args .copyRecord =>
    [⟨.mov .q (.reg .rdx) (.mem (fromReg .rbp 184)),7⟩,
     ⟨.mov .q (.mem (fromReg .r12 216)) (.reg .rdx),8⟩,
     ⟨.lea .q .rdi (fromReg .r12 224),8⟩,
     ⟨.lea .q .rsi (fromReg .rbp 192),7⟩]
  | .args .message =>
    [⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩]
  | .args .encode =>
    [⟨.lea .q .rax (fromReg .r15 6776),7⟩,
     ⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,
     ⟨.mov .q (.mem (fromReg .rax 0)) (.imm 1304),7⟩,
     ⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,
     ⟨.mov .q (.reg .rdi) (.reg .r12),3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩,
     ⟨.lea .q .rdx (fromReg .r13 72),4⟩,
     ⟨.lea .q .rcx (fromReg .r15 5472),7⟩,
     ⟨.lea .q .r8 (fromReg .r15 6776),7⟩]
  | .test .encoded =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
     ⟨.jcc .ne 63,2⟩]
  | .args .send =>
    [⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,
     ⟨.lea .q .rsi (fromReg .rbx 72),4⟩]
  | .args .copyNonce =>
    [⟨.lea .q .rdi (fromReg .rbx 112),4⟩,
     ⟨.lea .q .rsi (fromReg .r12 16),5⟩,
     ⟨.mov .d (.reg .rdx) (.imm 12),5⟩]
  | .args .resend =>
    [⟨.mov .b (.mem (fromReg .rbx 124)) (.imm 2),4⟩,
     ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 24)),4⟩,
     ⟨.bin .add .q (.reg .rax) (.imm 1000),6⟩,
     ⟨.mov .q (.mem (fromReg .rbx 128)) (.reg .rax),7⟩,
     ⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩]
  | .exit =>
    [⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩,
     ⟨.pop .q (.reg .r15),2⟩,
     ⟨.pop .q (.reg .r14),2⟩,
     ⟨.pop .q (.reg .r13),2⟩,
     ⟨.pop .q (.reg .r12),2⟩,
     ⟨.pop .q (.reg .rbp),1⟩,
     ⟨.pop .q (.reg .rbx),1⟩,
     ⟨.ret,1⟩]
  | .call e => [callInstruction l e]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 129 := by
  cases r with
  | packet a b => cases l <;> cases a <;> cases b <;> decide +kernel
  | _ => cases l <;> decide +kernel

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

end Discv5.OnWhoareyou.X86_64
