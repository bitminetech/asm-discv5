import Models.Discv5ENRDecodeX86Image
import ImportedProofs.Secp256k1Verify.X86_64.Code

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Supplement the verified wrapper decoder only for the exact instruction
    forms used by the byte comparisons, pair loop and output flags. -/
def decodeChunk (b : Array UInt8) : Option Instr :=
  if b = #[0x48, 0x3d, 0x2c, 0x01, 0x00, 0x00] then
    some ⟨.bin .cmp .q (.reg .rax) (.imm 300), 6⟩
  else if b = #[0x0f, 0x86, 0xe5, 0x03, 0x00, 0x00] then
    some ⟨.jcc .be 0x3e5, 6⟩
  else if b = #[0x0f, 0x86, 0xbc, 0x03, 0x00, 0x00] then
    some ⟨.jcc .be 0x3bc, 6⟩
  else if b = #[0x80, 0x3f, 0x00] then
    some ⟨.bin .cmp .b (.mem {base := some .rdi}) (.imm 0), 3⟩
  else if b = #[0x49, 0xc7, 0xc7, 0x03, 0x00, 0x00, 0x00] then
    some ⟨.mov .q (.reg .r15) (.imm 3), 7⟩
  else if b = #[0x4c, 0x3b, 0x3c, 0x24] then
    some ⟨.bin .cmp .q (.reg .r15) (.mem {base := some .rsp}), 4⟩
  else if b = #[0x48, 0x3b, 0x0c, 0x24] then
    some ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  else if b = #[0x49, 0x0f, 0xbd, 0xc1] then
    some ⟨.bitcnt .bsr .q .rax (.reg .r9), 4⟩
  else if b = #[0x0f, 0xb7, 0x06] then
    some ⟨.movx .zero .d .w .rax (.mem {base := some .rsi}), 3⟩
  else if b = #[0x66, 0x41, 0x3b, 0x03] then
    some ⟨.bin .cmp .w (.reg .rax) (.mem {base := some .r11}), 4⟩
  else if b = #[0x41, 0x0f, 0xb7, 0x08] then
    some ⟨.movx .zero .d .w .rcx (.mem {base := some .r8}), 4⟩
  else if b = #[0x66, 0x41, 0x3b, 0x4b, 0x02] then
    some ⟨.bin .cmp .w (.reg .rcx) (.mem {base := some .r11, disp := 2}), 5⟩
  else if b = #[0x48, 0x83, 0x4c, 0x24, 0x18, 0x01] then
    some ⟨.bin .or .q (.mem {base := some .rsp, disp := 24}) (.imm 1), 6⟩
  else if b = #[0x66, 0x41, 0x3b, 0x43, 0x04] then
    some ⟨.bin .cmp .w (.reg .rax) (.mem {base := some .r11, disp := 4}), 5⟩
  else if b = #[0x49, 0x83, 0x4c, 0x24, 0x78, 0x01] then
    some ⟨.bin .or .q (.mem {base := some .r12, disp := 120}) (.imm 1), 6⟩
  else if b = #[0x41, 0x3b, 0x43, 0x08] then
    some ⟨.bin .cmp .d (.reg .rax) (.mem {base := some .r11, disp := 8}), 4⟩
  else if b = #[0x41, 0x80, 0x38, 0x00] then
    some ⟨.bin .cmp .b (.mem {base := some .r8}) (.imm 0), 4⟩
  else if b = #[0x49, 0x83, 0x4c, 0x24, 0x78, 0x02] then
    some ⟨.bin .or .q (.mem {base := some .r12, disp := 120}) (.imm 2), 6⟩
  else if b = #[0x41, 0x3b, 0x43, 0x0c] then
    some ⟨.bin .cmp .d (.reg .rax) (.mem {base := some .r11, disp := 12}), 4⟩
  else if b = #[0x49, 0x83, 0x4c, 0x24, 0x78, 0x04] then
    some ⟨.bin .or .q (.mem {base := some .r12, disp := 120}) (.imm 4), 6⟩
  else if b = #[0x41, 0x3b, 0x43, 0x10] then
    some ⟨.bin .cmp .d (.reg .rax) (.mem {base := some .r11, disp := 16}), 4⟩
  else if b = #[0x49, 0x83, 0x4c, 0x24, 0x78, 0x08] then
    some ⟨.bin .or .q (.mem {base := some .r12, disp := 120}) (.imm 8), 6⟩
  else if b = #[0x49, 0x3b, 0x43, 0x18] then
    some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11, disp := 24}), 4⟩
  else if b = #[0x41, 0x3a, 0x43, 0x20] then
    some ⟨.bin .cmp .b (.reg .rax) (.mem {base := some .r11, disp := 32}), 4⟩
  else if b = #[0x48, 0x83, 0x4c, 0x24, 0x18, 0x02] then
    some ⟨.bin .or .q (.mem {base := some .rsp, disp := 24}) (.imm 2), 6⟩
  else Discv5.Imported.Secp256k1Verify.X86_64.decodeChunk b

def flow (offset : Nat) (op : Instr) : Option Crypto.HMACSHA256.Flow :=
  match op.op with
  | .bitcnt .bsr .. => some .next
  | _ => Discv5.Imported.Secp256k1Verify.X86_64.flow offset op

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

theorem linked_layout (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len flow 0 (chunks layout)
      (callEdges layout) returnOffset = true := by
  cases layout <;> decide +kernel

end Discv5.ENRDecode.X86_64
