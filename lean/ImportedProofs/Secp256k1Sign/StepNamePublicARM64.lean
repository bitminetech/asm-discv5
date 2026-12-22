import ImportedProofs.Secp256k1Sign.StepNameRequestARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open RecordBuild.Change (window)

variable {v : State} {trace : List OwnedKey.ARM64.Access}

theorem KeyRun.public_input
    (_h : KeyRun l base s t n trace)
    (g : NameRequest base v s b p n) (pc : s.pc = base+380) :
    (keyEntry l base s).sp = s.sp ∧
    OwnedKey.ARM64.returnPC (keyEntry l base s) = base+384 ∧
    OwnedKey.ARM64.key (keyEntry l base s) = position v + 24 ∧
    OwnedKey.ARM64.keyLength (keyEntry l base s) = word b (p+16) ∧
    ∀ i < (word b (p+16)).toNat, OwnedKey.ARM64.keyByte (keyEntry l base s) i = Step.key b p i := by
  obtain ⟨k,length,info⟩ := g.args pc
  have size : s.readReg64 .x1 = word b (p+16) := by
    rw [length,info.length]
    exact BitVec.ofNat_toNat 64 _

  refine ⟨rfl,rfl,info.position,size,?_⟩
  intro i hi
  have fit : i < k := by rw [info.length];exact hi
  exact info.data i fit

end Discv5.Step.ARM64
