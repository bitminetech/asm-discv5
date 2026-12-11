import ImportedProofs.Discv5HashRISCV64.Retire
import Proofs.Discv5BucketRISCV64RAM
import Proofs.Discv5BucketRISCV64Spills

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access patchWord run_store_word OrdinaryWordWrite add_immediate)

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

def siteAt (linked : LinkedImage) (i : Fin 46) : Site :=
  (sites linked)[i.val]'(by cases linked <;> exact i.isLt)

theorem site_mem (linked : LinkedImage) (i : Fin 46) : siteAt linked i ∈ sites linked :=
  List.getElem_mem (by cases linked <;> exact i.isLt)

def sitePC (base : Address) (site : Site) : Address := base + BitVec.ofNat 64 site.offset
def fallingPC (base : Address) (site : Site) : Address := sitePC base site + BitVec.ofNat 64 site.encoding.width
def readyState (s : Machine) (base : Address) (site : Site) : Machine := put s .nextPC (fallingPC base site)

theorem store_step {linked : LinkedImage} {base stack address physical word : Address} {s : Machine} {site : Site}
    (mem : site ∈ sites linked) (rights : FetchRights linked base s) (pc : s.regs.get? .PC = some (sitePC base site))
    (src : regidx) (imm : BitVec 12) (shape : site.scalar = .STORE (imm, src, .Regidx 2, 8))
    (readyStack : (readyState s base site).regs.get? .x2 = some stack)
    (atAddress : stack + imm.signExtend 64 = address) (aligned : address.toNat % 8 = 0)
    (grant : OrdinaryWordWrite (readyState s base site) address physical)
    (value : (rX_bits src).run (readyState s base site) = .ok word (readyState s base site)) :
    LocalReplay linked base s [observeSite base s site]
      (put (patchWord (readyState s base site) physical word) .PC (fallingPC base site)) := by
  have store := run_store_word src imm grant aligned readyStack atAddress value
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run (readyState s base site) =
      .ok (.Retire_Success ()) (patchWord (readyState s base site) physical word) := by
    rw [shape]
    exact store
  have next : (patchWord (readyState s base site) physical word).regs.get? .nextPC =
      some (fallingPC base site) := by
    rw [Discv5.Bucket.RISCV64.word_regs]
    exact read_put _ _ _
  exact local_step mem rights pc executed next

theorem addi_step {linked : LinkedImage} {base value : Address} {s updated : Machine} {site : Site}
    (mem : site ∈ sites linked) (rights : FetchRights linked base s) (pc : s.regs.get? .PC = some (sitePC base site))
    (src dst : regidx) (imm : BitVec 12) (shape : site.scalar = .ITYPE (imm, src, dst, .ADDI))
    (read : (rX_bits src).run (readyState s base site) = .ok value (readyState s base site))
    (write : (wX_bits dst (value + imm.signExtend 64)).run (readyState s base site) = .ok () updated)
    (next : updated.regs.get? .nextPC = some (fallingPC base site)) :
    LocalReplay linked base s [observeSite base s site] (put updated .PC (fallingPC base site)) := by
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run (readyState s base site) =
      .ok (.Retire_Success ()) updated := by
    rw [shape]
    exact add_immediate imm src dst value read write
  exact local_step mem rights pc executed next

theorem allocate {linked : LinkedImage} {base sp : Address} {s : Machine}
    (rights : FetchRights linked base s) (pc : s.regs.get? .PC = some base)
    (stack : s.regs.get? .x2 = some sp) :
    LocalReplay linked base s [observeSite base s (siteAt linked 0)]
      (put (put (readyState s base (siteAt linked 0)) .x2 (sp - 448#64)) .PC (base + 2#64)) := by
  let site := siteAt linked 0
  let ready := readyState s base site
  have wordPC : sitePC base site = base := by
    have off : site.offset = 0 := by cases linked <;> rfl
    simp only [sitePC, off, BitVec.add_zero]
  have falls : fallingPC base site = base + 2#64 := by
    have size : site.encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, wordPC, size]
  have shape : site.scalar = .ITYPE (-448, .Regidx 2, .Regidx 2, .ADDI) := by cases linked <;> rfl
  have spReady : ready.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide)).trans stack
  have r : (rX_bits (.Regidx 2)).run ready = .ok sp ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x2 sp spReady]
  have w : (wX_bits (.Regidx 2) (sp + (-448 : BitVec 12).signExtend 64)).run ready =
      .ok () (put ready .x2 (sp - 448#64)) := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  have next : (put ready .x2 (sp - 448#64)).regs.get? .nextPC = some (fallingPC base site) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have checked := addi_step (site_mem linked 0) rights (wordPC.symm ▸ pc) _ _ _ shape r w next
  rw [falls] at checked
  exact checked

theorem spill_shape (linked : LinkedImage) (i : Nat) (fit : i < 13) :
    let site := siteAt linked ⟨i + 1, by omega⟩
    site.offset = 2 + 2 * i ∧ site.encoding.width = 2 ∧
      site.scalar = .STORE (BitVec.ofNat 12 (8 * i),
        .Regidx (Discv5.Bucket.RISCV64.saveIndex i), .Regidx 2, 8) := by
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases linked <;> exact ⟨rfl, rfl, rfl⟩

open Discv5.Bucket.RISCV64 (savedGpr saveIndex)

private theorem run_saved_reg (s : Machine) (i : Nat) (fit : i < 13) (v : Address)
    (known : savedGpr s i = some v) :
    (rX_bits (.Regidx (saveIndex i))).run s = .ok v s := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [savedGpr] at known <;>
    simp [saveIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
  · exact run_read s .x1 v known
  · exact run_read s .x8 v known
  · exact run_read s .x9 v known
  · exact run_read s .x18 v known
  · exact run_read s .x19 v known
  · exact run_read s .x20 v known
  · exact run_read s .x21 v known
  · exact run_read s .x22 v known
  · exact run_read s .x23 v known
  · exact run_read s .x24 v known
  · exact run_read s .x25 v known
  · exact run_read s .x26 v known
  · exact run_read s .x27 v known

theorem spill_one {linked : LinkedImage} {base stack physical word : Address} {s : Machine}
    (i : Nat) (fit : i < 13) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (2 + 2 * i)))
    (pointer : s.regs.get? .x2 = some stack)
    (aligned : (stack + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0)
    (saved : Discv5.Bucket.RISCV64.savedGpr s i = some word)
    (grant : OrdinaryWordWrite (put s .nextPC (base + BitVec.ofNat 64 (2 + 2 * (i + 1))))
       (stack + BitVec.ofNat 64 (8 * i)) physical) :
    let site := siteAt linked ⟨i + 1, by omega⟩
    let next := base + BitVec.ofNat 64 (2 + 2 * (i + 1))
    LocalReplay linked base s [observeSite base s site]
      (put (patchWord (put s .nextPC next) physical word) .PC next) := by
  intro site next
  obtain ⟨offset, width, scalar⟩ := spill_shape linked i fit
  have here : sitePC base site = base + BitVec.ofNat 64 (2 + 2 * i) := by
    rw [sitePC, offset]
  have there : fallingPC base site = next := by
    rw [fallingPC, here, width, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold next
    congr 2
  have advancing : readyState s base site = put s .nextPC next := by rw [readyState, there]
  have imm : (BitVec.ofNat 12 (8 * i)).signExtend 64 = BitVec.ofNat 64 (8 * i) := by
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have present : (readyState s base site).regs.get? .x2 = some stack := by
    rw [advancing, read_put_other _ _ _ _ (by decide)]
    exact pointer
  have value := run_saved_reg (readyState s base site) i fit word (by
    rw [advancing, Discv5.Bucket.RISCV64.saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved)
  have result := store_step (site_mem linked ⟨i + 1, by omega⟩) rights (here.symm ▸ pc)
    _ _ scalar present (congrArg (stack + ·) imm) aligned (advancing.symm ▸ grant) value
  rwa [advancing, there] at result

end Discv5.Hash.RISCV64
