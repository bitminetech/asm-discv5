import Models.Discv5SetEndpointRISCV64Guarantees

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (savedGpr)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.EntrySet (capacity slotSize)
open Discv5.EntrySet.RISCV64 (slotByte oldEntries)

def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p s base t trace, Entry p s base → Completed p base s t trace →
    Result p s t ∧
      ∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off
  abi := ∀ p s base t trace, Entry p s base → Completed p base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      ∀ i < 13, savedGpr t i = savedGpr s i
  memorySafety := ∀ p s base t trace, Entry p s base → Completed p base s t trace →
    (∀ e ∈ trace, EventGranted p s base e) ∧ RAMFrame p.ordinary s t ∧
      ∀ n u, NativeRun (link s) s n u → NativeStackBound s u
  termination := ∀ p s base, Entry p s base →
    ∃ t trace, Completed p base s t trace ∧ trace.length ≤ 29089 ∧
      NativeRun (link s) s trace.length t ∧
      (∀ n u, NativeRun (link s) s n u →
        ∃ remaining, NativeRun (link s) u remaining t ∧ n + remaining = trace.length) ∧
      (∀ n u, NativeRun (link s) s n u → n < trace.length → ∃ v, NativeStep u v)
  concurrency :=
    (∀ p s base t trace u n, Entry p s base → Completed p base s t trace →
      NativeRun (link s) s n u → ∀ peer byte, PeerOutside p s base peer →
        ObservedNativeRun base (link s) (patchRAM u peer byte) (trace.drop n) (patchRAM t peer byte)) ∧
    (∀ p q s u base other t v a b, Separate p q s u base other → Entry p s base → Entry q u other →
      Completed p base s t a → Completed q other u v b →
      ∀ e ∈ a, ∀ f ∈ b, ∀ physical,
        ¬(PhysicalWrite p e physical ∧ PhysicalTouch q f physical) ∧
        ¬(PhysicalWrite q f physical ∧ PhysicalTouch p e physical))
  publicTrace := ∀ p q s u base t v a b, Entry p s base → Entry q u base → SamePublic p q s u →
    Completed p base s t a → Completed q base u v b → a = b
  disclosure := ∀ p q s u base t v a b, Entry p s base → Entry q u base → SamePublic p q s u →
    Completed p base s t a → Completed q base u v b →
    a = b ∧ t.regs.get? .x10 = v.regs.get? .x10 ∧
      (∀ physical, ¬OwnsPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
      (∀ physical, ¬OwnsPhysical q u physical → v.mem[physical.toNat]? = u.mem[physical.toNat]?)
  timing := ∀ latency p q s u base t v a b, Entry p s base → Entry q u base → SamePublic p q s u →
    Completed p base s t a → Completed q base u v b → publicCost latency a = publicCost latency b
  effects := ∀ p s base t trace, Entry p s base → Completed p base s t trace → Kept s t

end Discv5.SetEndpoint.RISCV64
