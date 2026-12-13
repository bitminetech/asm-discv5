import ImportedProofs.Secp256k1PointMul.X86_64.Replay

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def doubleArguments : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩]

def addArguments : List Instr :=
  [⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 192}, 8⟩]

def doubleJump : Instr := ⟨.call (.rel 0x677), 5⟩
def addJump : Instr := ⟨.call (.rel 0xc2), 5⟩

def maskCode : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg .r12), 3⟩,
   ⟨.shift .shr .q (.reg .rax) (.imm8 6), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, index := some .rax, scale := .s8}), 5⟩,
   ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩,
   Crypto.X25519.Invert.X86_64.shiftByCL,
   ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩,
   negMask,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]

def selectionCode : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, index := some .rcx, scale := .s8}), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, index := some .rcx, scale := .s8, disp := 96}), 5⟩,
   ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩,
   ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩,
   ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, scale := .s8}) (.reg .rdx), 4⟩,
   ⟨.un .inc .d (.reg .rcx), 2⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 12), 3⟩,
   ⟨.jcc .b (-29#64), 2⟩]

def roundLatchCode : List Instr := [decrement, ⟨.jcc .ns (-92#64), 2⟩]

theorem double_arguments : checkFragment 0x11e doubleArguments = true := by decide +kernel
theorem add_arguments : checkFragment 0x129 addArguments = true := by decide +kernel
theorem double_call_decodes : decodeAt doubleCall = some doubleJump := by decide +kernel
theorem add_call_decodes : decodeAt addCall = some addJump := by decide +kernel
theorem mask_decodes : checkFragment 0x13e maskCode = true := by decide +kernel
theorem selection_decodes : checkFragment 0x158 selectionCode = true := by decide +kernel
theorem round_latch_decodes : checkFragment 0x175 roundLatchCode = true := by decide +kernel

end Discv5.Imported.Secp256k1PointMul.X86_64
