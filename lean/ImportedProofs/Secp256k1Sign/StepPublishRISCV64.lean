import ImportedProofs.Secp256k1Sign.StepQueueCursorRISCV64
import ImportedProofs.Secp256k1Sign.StepInitialized

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.RISCV64
open AES128GHASH.RV64 (octets)

theorem Reseeding.Return.publish {layout ordinary p which m plan tr u final}
    (r : Reseeding.Return layout ordinary p which (base + relative l .reseed)
      (seedEntry l base t) m i plan tr u final)
    (h : BeforeReseed base s t (now s))
    (time : now s = (Discv5.Step.start i es).now)
    (clock : ClockWords (t.mem) (s.reg 9) (s.reg 20) (s.reg 21) (now s))
    (apart : ∀ q, ClockBytes (s.reg 9) (s.reg 20) q →
      Init.RISCV64.SeedApart layout p which (base + relative l .reseed) (seedEntry l base t) q)
    (mapped : ∀ k : Fin 32, layout.observed (s.reg 9+112#64+BitVec.ofNat 64 k.val)) :
    ClockWords (u.mem) (s.reg 9) (s.reg 20) (s.reg 21) (Discv5.Step.start i es).now ∧
    octets (u.mem) (s.reg 9+112) 32 = (Discv5.Step.start i es).key.toList := by
  rw [time] at clock
  refine ⟨clock.keep ?_,?_⟩
  · intro q hq
    have mem : (seedEntry l base t).mem = t.mem := by simp [seedEntry,entryState,CPU.put]
    have keep := r.outside q (apart _ hq)
    rw [mem] at keep
    exact keep
  · have state : (seedEntry l base t).reg 10 = t.reg 10 := by simp [seedEntry,entryState,CPU.put,CPU.reg]
    have digest := r.digest
    rw [Discv5.Reseed.RISCV64.key,state,h.state,physicalDigest_view r.view mapped] at digest
    exact Discv5.IDSign.digest_octets digest

end Discv5.Step.RISCV64
