import ImportedProofs.Secp256k1Sign.StepSeedRISCV64
import ImportedProofs.Secp256k1Sign.StepClockFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Discv5.Reseed.RISCV64 (WrapperFetchPermission)

variable {l : LinkLayout} {base : Word} {s t : CPU} {i : Input}

def seedEntry (l : LinkLayout) (base : Word) (t : CPU) := entryState l .reseed base t

theorem BeforeReseed.fetch (h : BeforeReseed base s t (now s)) (code : Installed l base t) :
    t.pc.toNat % 2 = 0 ∧ WrapperFetchPermission t ∧
    instructionBits t.mem t.pc = (callSite l .reseed).encoding.fetchResult :=
  code.call .reseed (by rw [location];exact h.pc)

theorem BeforeReseed.payload (h : BeforeReseed base s t (now s))
    (src : ClockInput s.mem (s.reg 9) (s.reg 18) i)
    (apart : SeedSpace (s.reg 9) (s.reg 18) (s.reg 20)) (es : List Event) :
    let u := seedEntry l base t
    SeedInput u.mem (Discv5.Reseed.RISCV64.key u) (u.reg 11) i ∧ now s = (Discv5.Step.start i es).now := by
  have state : (seedEntry l base t).reg 10 = t.reg 10 := by
    simp [seedEntry,entryState,CPU.put,CPU.reg]
  have entropy : (seedEntry l base t).reg 11 = t.reg 11 := by
    simp [seedEntry,entryState,CPU.put,CPU.reg]
  have mem : (seedEntry l base t).mem = t.mem := by simp [seedEntry,entryState,CPU.put]
  dsimp only
  rw [Discv5.Reseed.RISCV64.key,state,entropy,mem,h.state,h.entropy,h.memory]
  refine ⟨src.after apart,?_⟩
  rw [now,prior,sample,src.prior,src.sample]
  rfl

end Discv5.Step.RISCV64
