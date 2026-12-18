import ImportedProofs.Discv5HandleMessage.RISCV64Moves

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open OnPong.RISCV64 (CopyArgs CopyMapping Returned copyPlacement)
open RequestDispatch (Copied)
variable {u t : Machine} {dst src : Word} {n : Nat} {code : Address → Prop}
  {k : SiteIndex}

theorem move_back (ret : Returned (moveCall base k s) t) :
    t.regs.get? .PC = some (sitePC base k) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ j, 0 < j → j < 13 → savedGpr t j = savedGpr s j) := by
  have lr : (moveCall base k s).regs.get? .x1 = some (sitePC base k) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  refine ⟨?_,?_,?_⟩
  · rw [ret.pc,link,lr]; rfl
  · rw [ret.sp]
    simp (disch := decide) only [moveCall,called,read_put_other]
  · intro j lo hi
    rw [ret.saved j hi]
    have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [moveCall,called,savedGpr,read_put_other]

theorem move_abi {ys} (entry : Copy.RISCV64.Entry (copyPlacement p) base u)
    (run : Copy.RISCV64.Call base u t ys) : Returned u t := by
  have abi := links.copy.abi (copyPlacement p) base u t ys entry run
  obtain ⟨env,sp,pc⟩ := abi
  refine ⟨pc,sp,?_,Prod.ext (env.protectedRegisters .x3 rfl) (env.protectedRegisters .x4 rfl)⟩
  intro i hi
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact env.protectedRegisters .x1 rfl
  · exact env.protectedRegisters .x8 rfl
  · exact env.protectedRegisters .x9 rfl
  · exact env.protectedRegisters .x18 rfl
  · exact env.protectedRegisters .x19 rfl
  · exact env.protectedRegisters .x20 rfl
  · exact env.protectedRegisters .x21 rfl
  · exact env.protectedRegisters .x22 rfl
  · exact env.protectedRegisters .x23 rfl
  · exact env.protectedRegisters .x24 rfl
  · exact env.protectedRegisters .x25 rfl
  · exact env.protectedRegisters .x26 rfl
  · exact env.protectedRegisters .x27 rfl

theorem move_progress (args : CopyArgs dst src n u) (ranges : Ranges l dst src n)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (pc : u.regs.get? .PC = some (childPC base .copy))
    (lr : u.regs.get? .x1 = some (Copy.RISCV64.link u))
    (sp : ∃ v, u.regs.get? .x2 = some v ∧ v.toNat % 16 = 0)
    (mapping : CopyMapping p (childPC base .copy) u code)
    (distinct : Reply.RISCV64.Unique p l code) :
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u ∧
    ∃ t xs, Copy.RISCV64.Call (childPC base .copy) u t xs ∧ xs.length ≤ 7 * n + 4 ∧
      Returned u t ∧ Copied l code dst src n (ramView p u) (ramView p t) ∧
      (∀ event ∈ xs, ∀ g ∈ event.granules,
        Span (Copy.RISCV64.codeRegion (childPC base .copy)) g.1 g.2 ∧
        ∀ j, j < g.2 → (copyPlacement p).executable (g.1 + BitVec.ofNat 64 j)) ∧
      (∀ addr ∈ xs.filterMap Copy.RISCV64.Access.read,
        (Copy.RISCV64.input u).Contains addr ∧ (copyPlacement p).readable addr) ∧
      (∀ addr ∈ xs.filterMap Copy.RISCV64.Access.write,
        (Copy.RISCV64.output u).Contains addr ∧ (copyPlacement p).writable addr) ∧
      RAMFrame (copyPlacement p).ordinary u t := by
  have entry := copy_entry args ranges free pc lr sp mapping
  obtain ⟨t,xs,run,bound⟩ := copy_progress args entry
  have safe := links.copy.memorySafety (copyPlacement p) (childPC base .copy) u t xs entry run
  have ret := move_abi entry run
  have bytes := copy_effect (l := l) (code := code) args ranges distinct entry run
  exact ⟨entry,t,xs,run,bound,ret,bytes,safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.2⟩

end Discv5.HandleMessage.RISCV64
