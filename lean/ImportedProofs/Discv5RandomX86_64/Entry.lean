import ImportedProofs.Discv5RandomX86_64.Child
import ImportedProofs.Discv5ReseedX86_64.Entry

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (privateStack originalReturn locals own_base_nat local_base_nat child_stack_nat valid_within)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def program (base : Val) : Region := ⟨base, extent⟩
def keyState (s : Cpu) : Region := ⟨s.regs.get .rdi + 112#64,32⟩
def countState (s : Cpu) : Region := ⟨s.regs.get .rdi + 144#64,8⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi,(s.regs.get .rdx).toNat⟩

def scope (base sha : Val) (s : Cpu) : BorrowScope where
  shared p := (program base).Contains p ∨ (imageRegion sha).Contains p ∨
    (originalReturn s).Contains p ∨ (keyState s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (countState s).Contains p ∨ (output s).Contains p

structure Entry (base sha : Val) (d : UInt32) (s : Cpu) (authority : Authority) : Prop where
  live : s.ms = none
  ip : s.rip = base
  linked : DirectCall base sha d
  loaded : Loaded base d s.mem
  shaLoaded : ImageLoaded sha s.mem
  forward : s.flags.df = false
  stackBelow : 664 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  returnValid : (originalReturn s).Valid
  programValid : (program base).Valid
  shaValid : (imageRegion sha).Valid
  keyValid : (keyState s).Valid
  countValid : (countState s).Valid
  outputValid : (output s).Valid
  separate : ∀ p,
    (scope base sha s).exclusive p → ¬ (scope base sha s).shared p
  separateState : (countState s).Disjoint (output s)
  separateStackCount : (privateStack s).Disjoint (countState s)
  separateStackOutput : (privateStack s).Disjoint (output s)
  baseCanonical : ∀ p, (scope base sha s).protected p → canonical p = true
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  readable : ∀ p, (scope base sha s).shared p ∨ (privateStack s).Contains p ∨
      (countState s).Contains p → authority.readable p
  writable : ∀ p, (scope base sha s).exclusive p → authority.writable p
  executable : ∀ p, (program base).Contains p ∨ (imageRegion sha).Contains p →
      authority.executable p

structure LoopAt (base : Val) (orig s : Cpu) (consumed : Nat) : Prop where
  live : s.ms = none
  pc : s.rip = base + 23#64
  stackAt : stack s = locals orig
  statePtr : s.regs.get .rbx = orig.regs.get .rdi
  dst : s.regs.get .rbp = (output orig).base + BitVec.ofNat 64 consumed
  left : (s.regs.get .r12).toNat + consumed = (output orig).bytes
  forward : s.flags.df = false

theorem local_geometry (orig : Cpu) (stackBelow : 664 ≤ (orig.regs.get .rsp).toNat) :
    (Region.mk (locals orig) 152).Valid ∧
    Discv5.Reseed.X86_64.Within (privateStack orig) ⟨locals orig,152⟩ :=
  let geo := Discv5.Reseed.X86_64.geometry orig stackBelow
  ⟨geo.localValid,geo.localInside⟩

theorem source_outside {base sha d authority orig s}
    (entry : Entry base sha d orig authority) (stackAt : stack s = locals orig)
    (statePtr : s.regs.get .rbx = orig.regs.get .rdi) : SourcesOutside s := by
  have geometry := local_geometry orig entry.stackBelow
  have pointed : key s = (keyState orig).base := by simp [key, keyState, statePtr]
  have count : (keyState orig).base + BitVec.ofNat 64 32 = (countState orig).base := by
    simp [keyState, countState, BitVec.add_assoc]
  intro i bound
  rw [stackAt]
  apply caller_outside_delta ⟨locals orig,152⟩ geometry.1
  intro inLocal
  have inStack := geometry.2.contained _ inLocal
  by_cases inKey : i < 32
  · have there : (keyState orig).Contains (key s + BitVec.ofNat 64 i) := by
      rw [pointed]
      exact caller_region_contains_offset _ entry.keyValid _ inKey
    exact entry.separate _ (Or.inl inStack) (Or.inr (Or.inr (Or.inr there)))
  · have offset : i = 32 + (i - 32) := by omega
    have loc : key s + BitVec.ofNat 64 i = (countState orig).base + BitVec.ofNat 64 (i - 32) := by
      rw [pointed]
      nth_rw 1 [offset]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, count]
    have there : (countState orig).Contains (key s + BitVec.ofNat 64 i) := by
      rw [loc]
      exact caller_region_contains_offset _ entry.countValid _ (by change i - 32 < 8; omega)
    exact entry.separateStackCount _ ⟨inStack,there⟩

end Discv5.Random.X86_64
