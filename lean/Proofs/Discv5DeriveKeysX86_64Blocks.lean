import Proofs.Discv5DeriveKeysX86_64Call

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Poly1305.X86_64 (move)

set_option maxRecDepth 32768
set_option maxHeartbeats 8500000

def saltCode : List Instr :=
  [storeImm .rsp 80 63 9,
   storeImm .rsp 64 88 9,
   storeImm .rsp 72 24 9,
   ⟨.lea .q .rdi {base := some .rsp, disp := 88}, 5⟩,
   move .rsi .r12,
   ⟨.mov .d (.reg .rdx) (.imm 63), 5⟩]

def extractCode : List Instr :=
  [storeImm .rsp 152 136 12,
   storeImm .rsp 304 32 12,
   storeImm .rsp 288 56 12,
   storeImm .rsp 296 24 12,
   ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩,
   ⟨.lea .q .rsi {base := some .rsp, disp := 0}, 4⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 152}, 8⟩,
   ⟨.lea .q .rcx {base := some .rsp, disp := 312}, 8⟩]

def labelCode : List Instr :=
  [storeImm .rsp 360 90 12,
   storeImm .rsp 344 120 12,
   storeImm .rsp 352 24 12,
   ⟨.lea .q .rdi {base := some .rsp, disp := 368}, 8⟩,
   ⟨.lea .q .rsi {ripRel := true, disp := -329}, 7⟩,
   ⟨.mov .d (.reg .rdx) (.imm 26), 5⟩]

def idsCode : List Instr :=
  [move .rdi .rax,
   move .rsi .r13,
   ⟨.mov .d (.reg .rdx) (.imm 64), 5⟩]

def expandCode : List Instr :=
  [storeImm .rsp 464 32 12,
   storeImm .rsp 472 224 12,
   ⟨.lea .q .rax {base := some .rsp, disp := 696}, 8⟩,
   storeImm .rax 16 0 8,
   storeImm .rax 0 56 7,
   storeImm .rax 8 24 8,
   ⟨.lea .q .rdi {base := some .rsp, disp := 288}, 8⟩,
   ⟨.lea .q .rsi {base := some .rsp, disp := 344}, 8⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 464}, 8⟩,
   ⟨.lea .q .rcx {base := some .rsp, disp := 472}, 8⟩,
   ⟨.lea .q .r8 {base := some .rsp, disp := 696}, 8⟩]

inductive Setup where
  | salt | extract | label | ids | expand

def Setup.offset : Setup → Nat
  | .salt => 0x53
  | .extract => 0x80
  | .label => 0xce
  | .ids => 0x10b
  | .expand => 0x11b

def Setup.code : Setup → List Instr
  | .salt => saltCode
  | .extract => extractCode
  | .label => labelCode
  | .ids => idsCode
  | .expand => expandCode

def Setup.edge : Setup → Edge
  | .salt => .salt
  | .extract => .extract
  | .label => .label
  | .ids => .ids
  | .expand => .expand

theorem Setup.checked (block : Setup) (layout : LinkLayout) :
    checkPath layout block.offset block.code = true := by
  cases block <;> cases layout <;> decide +kernel

end Discv5.DeriveKeys.X86_64
