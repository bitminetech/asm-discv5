import ImportedProofs.Secp256k1Sign.RecordPushX86_64
import X86.Effects

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 42000
set_option maxHeartbeats 21000000

def initIndex : Instr := ⟨.bin .xor .d (.reg .r12) (.reg .r12),3⟩
def compareCount : Instr :=
  ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx,disp := 496}),7⟩
def gate : List Instr := [compareCount,⟨.jcc .ae 51,2⟩]
def locate : List Instr :=
  [⟨.imulr .q .rcx (.reg .r12) (some 96),4⟩,
   ⟨.lea .q .r13 {base := some .rbx,index := some .rcx,disp := 504},8⟩]
def advance : List Instr :=
  [⟨.un .inc .q (.reg .r12),3⟩,⟨.jmp (.rel (-60)),2⟩]

theorem loop_decode (l : LinkLayout) :
    [32,35,42,44,48,90,93].map (decodeAt l) =
      (initIndex :: (gate ++ locate ++ advance)).map some := by
  cases l <;> decide +kernel

theorem product (i : Nat) (fit : i < 16) :
    (Value.imulPair .q (BitVec.ofNat 64 i) 96#64).1 = BitVec.ofNat 64 (96 * i) := by
  exact (show ∀ x : Fin 16, (Value.imulPair .q (BitVec.ofNat 64 x.val) 96#64).1 =
    BitVec.ofNat 64 (96 * x.val) from by decide +kernel) ⟨i,fit⟩

end Discv5.RecordBuild.X86_64
