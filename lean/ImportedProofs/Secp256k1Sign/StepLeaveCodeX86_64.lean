import ImportedProofs.Secp256k1Sign.StepFinishX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

def successOps : List Instr := [⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
def leaveOps := Crypto.HMACSHA256.X86_64.returnCode 24#64 4

set_option maxHeartbeats 48000000 in
theorem final_decoded (l : LinkLayout) : Matches l (located 708 (successOps ++ leaveOps)) := by
  have all : (located 708 (successOps ++ leaveOps)).all
      (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  exact fun p h => of_decide_eq_true (List.all_eq_true.mp all p h)

theorem success_fragment (l : LinkLayout) (pc : s.rip = base+708) :
    Fragment l base s successOps :=
  .atOffset 708 _ ((final_decoded l).slice 0 _ _ rfl) (by decide +kernel) pc

theorem leave_fragment (l : LinkLayout) (pc : s.rip = base+710) :
    Fragment l base s leaveOps :=
  .atOffset 710 _ ((final_decoded l).slice 1 _ _ rfl) (by decide +kernel) pc

end Discv5.Step.X86_64
