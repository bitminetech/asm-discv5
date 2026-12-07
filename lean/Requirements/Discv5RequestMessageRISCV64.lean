import Models.Discv5RequestMessageRISCV64Contract

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (savedGpr view)

def requirements : Requirements where
  image := image
  reference := ∀ p s base t trace, Entry p s base → Completed base s t trace → outputAgrees p s t
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    (∀ e ∈ trace, Granted p s base e) ∧ Frame p s t
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧ trace.length ≤ 9600 ∧
    (∀ u obs, Completed base s u obs → u = t ∧ obs = trace) ∧
    (∀ u obs, Replay base (link s) s obs u → obs.length ≤ trace.length)
  concurrency :=
    (∀ p s base t trace writes, Entry p s base → Completed base s t trace → PeerWrites p s base writes →
      (∀ e ∈ trace, ∀ w ∈ writes,
        (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ w.1) ∧
        (∀ a n, e.read = some (a, n) → ∀ i < n, p.physical (a + BitVec.ofNat 64 i) ≠ w.1) ∧
        (∀ a n, e.write = some (a, n) → ∀ i < n, p.physical (a + BitVec.ofNat 64 i) ≠ w.1)) ∧
      (∀ w ∈ writes, t.mem[w.1.toNat]? = s.mem[w.1.toNat]?)) ∧
    (∀ p s base t trace writes, Entry p s base → Completed base s t trace → PeerWrites p s base writes →
      Entry p (applyWrites s writes) base →
      ∃ u, Completed base (applyWrites s writes) u trace ∧
        (∀ bytes, resultBytes p s = .ok bytes →
          Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t bytes.length (destination s) =
            Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) u bytes.length (destination s)) ∧
        Frame p (applyWrites s writes) u)
  publicTrace := ∀ p base a b af bf left right, Entry p a base → Entry p b base → SamePublic p a b →
    Completed base a af left → Completed base b bf right →
    left = right ∧ af.regs.get? .PC = bf.regs.get? .PC
  disclosure := ∀ p base a b af bf left right, Entry p a base → Entry p b base → SamePublic p a b →
    requestIdValue p a = requestIdValue p b → Completed base a af left → Completed base b bf right →
    ∃ bytes, resultBytes p a = .ok bytes ∧
      Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) af bytes.length (destination a) =
        Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) bf bytes.length (destination b)
  timing := ∀ cost p base a b af bf left right, Entry p a base → Entry p b base → SamePublic p a b →
    Completed base a af left → Completed base b bf right → traceCost cost left = traceCost cost right
  effects := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.cycleCount = s.cycleCount ∧
    t.choiceState = s.choiceState ∧ (∀ a, inRegion (code base) a → (view p t).byteAt a = (view p s).byteAt a) ∧
    (∀ e ∈ trace, inRegion (code base) e.pc)

end Discv5.RequestMessage.RISCV64
