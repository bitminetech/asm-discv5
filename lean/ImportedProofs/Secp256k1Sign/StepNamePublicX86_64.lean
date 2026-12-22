import ImportedProofs.Secp256k1Sign.StepNameRequestX86_64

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

open RecordBuild.Change (window)
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

variable {v : Cpu} {trace : List OwnedKey.X86_64.Access}

theorem KeyRun.public_input {auth : OwnedKey.X86_64.Authority}
    (h : KeyRun l base s t n auth trace)
    (g : NameRequest base v s b p n) (pc : s.rip = base+406) :
    (enter l .ownedKey base s).regs.rsp = s.regs.rsp - 8 ∧
    OwnedKey.X86_64.continuation (enter l .ownedKey base s) = base+411 ∧
    OwnedKey.X86_64.key (enter l .ownedKey base s) = position v + 24 ∧
    OwnedKey.X86_64.keyLength (enter l .ownedKey base s) = word b (p+16) ∧
    ∀ i < (word b (p+16)).toNat, OwnedKey.X86_64.keyByte (enter l .ownedKey base s) i = Step.key b p i := by
  obtain ⟨k,length,info⟩ := g.args pc
  have size : s.regs.rsi = word b (p+16) := by
    rw [length,info.length]
    exact BitVec.ofNat_toNat 64 _

  refine ⟨rfl,read_write_word _ _ _,info.position,size,?_⟩
  intro i hi
  have fit : i < k := by rw [info.length];exact hi
  change (s.mem.writeSize .q (s.regs.rsp-8) (base+411)).read
      (s.regs.rdi + BitVec.ofNat 64 i) = _
  exact (writeN_outside s.mem _ _ (base+411) 8 (h.apart i (by rw [size];exact hi))).trans
    (info.data i fit)

end Discv5.Step.X86_64
