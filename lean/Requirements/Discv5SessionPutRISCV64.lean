import Requirements.Discv5SessionPutRISCV64Boundary
import Requirements.Discv5SessionFindRISCV64

namespace Discv5.SessionPut.RISCV64

open LeanRV64D
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.StoreBE.RISCV64 (patchRAM)

def localOperation : instruction → Bool
  | .BTYPE (_, _, _, .BGEU) | .RTYPE (_, _, _, .SUB) |
    .JAL (-178, .Regidx 1) | .JAL (-6184, .Regidx 1) | .JAL (-6198, .Regidx 1) => true
  | other => Discv5.SessionFind.RISCV64.localOperation other

def requirements : Requirements where
  image := image
  reference := ∀ p s t base trace, Entry p s base → Completed base s t trace →
    t.regs.get? .x10 = some (SelectedAddress p s) ∧
    (∀ i < 112, (view p t).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) = payloadByte (resultPayload p s) i) ∧
    (∀ addr, (tableLoan p s).Contains addr → ¬ (outputSlot p s).Contains addr →
      (view p t).byteAt addr = (view p s).byteAt addr)
  abi := ∀ p s t base trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Discv5.SessionFind.RISCV64.Kept s t
  memorySafety := ∀ p s t base trace, Entry p s base → Completed base s t trace →
    GrantedTrace p s base trace ∧
    (∀ phys, ¬OwnedPhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?) ∧
    (∀ u head, Replay base (link s) s head u → GrantedTrace p s base head)
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧ trace.length ≤ 155945 ∧
    (∀ u other, Completed base s u other → u = t ∧ other = trace) ∧
    (∀ u head, Replay base (link s) s head u →
      ∃ tail, trace = head ++ tail ∧ Replay base (link s) u tail t)
  concurrency := (∀ p s t base trace phys, Entry p s base → Completed base s t trace →
      Peer p s base phys → ∀ e ∈ trace,
      (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ phys) ∧
      (∀ a w, e.read = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys) ∧
      (∀ a w, e.write = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys)) ∧
    (∀ p s t u base trace head phys value, Entry p s base → Completed base s t trace →
      Peer p s base phys → Replay base (link s) s head u →
      Replay base (link s) (patchRAM u phys value) (trace.drop head.length) (patchRAM t phys value))
  publicTrace := ∀ p q s u t v base x y, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t x → Completed base u v y → x = y ∧ t.regs.get? .PC = v.regs.get? .PC
  disclosure := ∀ p q s u t v base x y, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t x → Completed base u v y → t.regs.get? .x10 = v.regs.get? .x10
  timing := ∀ (latency : Access → Nat) p q s u t v base x y, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t x → Completed base u v y → (x.map latency).sum = (y.map latency).sum
  effects := (∀ site ∈ sites, localOperation site.scalar = true) ∧
    ∀ p s t base trace, Entry p s base → Completed base s t trace →
      t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount

end Discv5.SessionPut.RISCV64
