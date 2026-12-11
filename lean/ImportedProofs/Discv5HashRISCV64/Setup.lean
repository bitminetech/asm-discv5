import ImportedProofs.Discv5HashRISCV64.Arguments

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access patchWord OrdinaryWordWrite word_regs)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

structure Inputs where
  source : Address
  length : Address
  digest : Address
  selector : Address

structure HeaderBacking where
  capacity : Address
  offset : Address
  length : Address

def rawSlot (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 n

def stepReg (s : Machine) (next : Address) (dst : Register) (v : RegisterType dst) : Machine :=
  put (put (put s .nextPC next) dst v) .PC next

def stepWord (s : Machine) (next physical value : Address) : Machine :=
  put (patchWord (put s .nextPC next) physical value) .PC next

def copyArgumentStates (base stack : Address) (m : Machine) (a : Inputs) (p : HeaderBacking) : Nat → Machine
  | 0 => m
  | 1 => stepReg m (rawSlot base 30) .x9 a.digest
  | 2 => stepReg (copyArgumentStates base stack m a p 1) (rawSlot base 32) .x18 a.selector
  | 3 => stepReg (copyArgumentStates base stack m a p 2) (rawSlot base 36) .x5 328
  | 4 => stepWord (copyArgumentStates base stack m a p 3) (rawSlot base 38) p.capacity 328
  | 5 => stepReg (copyArgumentStates base stack m a p 4) (rawSlot base 40) .x5 24
  | 6 => stepWord (copyArgumentStates base stack m a p 5) (rawSlot base 42) p.offset 24
  | 7 => stepWord (copyArgumentStates base stack m a p 6) (rawSlot base 44) p.length a.length
  | 8 => stepReg (copyArgumentStates base stack m a p 7) (rawSlot base 46) .x12 a.length
  | 9 => stepReg (copyArgumentStates base stack m a p 8) (rawSlot base 48) .x11 a.source
  | 10 => stepReg (copyArgumentStates base stack m a p 9) (rawSlot base 50) .x10 (stack + 136#64)
  | _ + 11 => m

theorem stepReg_read {s : Machine} {k dst : Register} {v : RegisterType dst} {next : Address}
    (pc : k ≠ .PC) (changed : k ≠ dst) (nextPC : k ≠ .nextPC) :
    (stepReg s next dst v).regs.get? k = s.regs.get? k := by
  simp only [stepReg, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed,
    read_put_other _ _ _ _ nextPC]

theorem stepReg_same {s : Machine} {dst : Register} {v : RegisterType dst} {next : Address}
    (pc : dst ≠ .PC) : (stepReg s next dst v).regs.get? dst = some v := by
  simp only [stepReg, read_put_other _ _ _ _ pc, read_put]

theorem stepReg_pc (s : Machine) (dst : Register) (v : RegisterType dst) (next : Address) :
    (stepReg s next dst v).regs.get? .PC = some next := read_put _ _ _

theorem stepWord_read {s : Machine} {k : Register} {physical value next : Address}
    (pc : k ≠ .PC) (nextPC : k ≠ .nextPC) : (stepWord s next physical value).regs.get? k = s.regs.get? k := by
  simp only [stepWord, read_put_other _ _ _ _ pc, word_regs, read_put_other _ _ _ _ nextPC]

theorem stepWord_pc (s : Machine) (next physical value : Address) :
    (stepWord s next physical value).regs.get? .PC = some next := read_put _ _ _

theorem assignSelector {linked : LinkedImage} {s : Machine} {base v : Address}
    (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (rawSlot base 30)) (arg : s.regs.get? .x13 = some v) :
    LocalReplay linked base s [observeSite base s (siteAt linked 15)] (stepReg s (rawSlot base 32) .x18 v) := by
  let site := siteAt linked 15
  let ready := readyState s base site
  have here : sitePC base site = rawSlot base 30 := by cases linked <;> rfl
  have there : fallingPC base site = rawSlot base 32 := by
    have width : site.encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
  have shape : site.scalar = .RTYPE (.Regidx 13, .Regidx 0, .Regidx 18, .ADD) := by cases linked <;> rfl
  have argReady : ready.regs.get? .x13 = some v :=
    (read_put_other _ _ _ _ (by decide)).trans arg
  have read : (rX_bits (.Regidx 13)).run ready = .ok v ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x13 v argReady]
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have write : (wX_bits (.Regidx 18) v).run ready = .ok () (put ready .x18 v) := rfl
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run ready =
      .ok (.Retire_Success ()) (put ready .x18 v) := by
    rw [shape]
    change (execute_RTYPE (.Regidx 13) (.Regidx 0) (.Regidx 18) .ADD).run ready = _
    simp only [execute_RTYPE, run_bind, zero, read, BitVec.zero_add, write, run_pure, RETIRE_SUCCESS]
  have next : (put ready .x18 v).regs.get? .nextPC = some (fallingPC base site) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have loadedPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    change s.regs.get? .PC = some (sitePC base site)
    rwa [here]
  have path := local_step (site := site) (site_mem linked 15) rights loadedPC executed next
  simpa only [ready, readyState, stepReg, there] using path

def setupSite (linked : LinkedImage) (i : Fin 10) : Site :=
  siteAt linked ⟨14 + i.val, by omega⟩

theorem setup_step {linked : LinkedImage} {base stack : Address} {m : Machine}
    {a : Inputs} {p : HeaderBacking}
    (entryPC : m.regs.get? .PC = some (rawSlot base 28))
    (input0 : m.regs.get? .x10 = some a.source)
    (input1 : m.regs.get? .x11 = some a.length)
    (input2 : m.regs.get? .x12 = some a.digest)
    (input3 : m.regs.get? .x13 = some a.selector)
    (sp : m.regs.get? .x2 = some stack)
    (rights : ∀ i : Fin 10, FetchRights linked base (copyArgumentStates base stack m a p i))
    (capacityAligned : (stack + 112#64).toNat % 8 = 0)
    (offsetAligned : (stack + 120#64).toNat % 8 = 0)
    (lengthAligned : (stack + 128#64).toNat % 8 = 0)
    (capacity : OrdinaryWordWrite (readyState (copyArgumentStates base stack m a p 3) base (setupSite linked 3))
        (stack + 112#64) p.capacity)
    (offset : OrdinaryWordWrite (readyState (copyArgumentStates base stack m a p 5) base (setupSite linked 5))
        (stack + 120#64) p.offset)
    (length : OrdinaryWordWrite (readyState (copyArgumentStates base stack m a p 6) base (setupSite linked 6))
        (stack + 128#64) p.length)
    (i : Fin 10) :
    LocalReplay linked base (copyArgumentStates base stack m a p i)
      [observeSite base (copyArgumentStates base stack m a p i) (setupSite linked i)]
      (copyArgumentStates base stack m a p (i.val + 1)) := by
  have member (j : Fin 10) : setupSite linked j ∈ sites linked :=
    site_mem linked ⟨14 + j.val, by omega⟩
  have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_ofNat, Nat.reduceMod, Nat.reduceAdd] at *
  · change LocalReplay linked base (copyArgumentStates base stack m a p 0)
      [observeSite base (copyArgumentStates base stack m a p 0) (setupSite linked 0)]
      (copyArgumentStates base stack m a p 1)
    have here : sitePC base (setupSite linked 0) = rawSlot base 28 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 0) = rawSlot base 30 := by
      have width : (setupSite linked 0).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 0).scalar = .RTYPE (.Regidx 12, .Regidx 0, .Regidx 9, .ADD) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 0).regs.get? .PC = some (sitePC base (setupSite linked 0)) := by
      rw [here]
      simpa only [copyArgumentStates] using entryPC
    have one := move_argument (member 0) (show FetchRights linked base (copyArgumentStates base stack m a p 0) from rights 0) current .x12 .x9 shape (by simpa only [copyArgumentStates, Gpr.read] using input2)
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 1)
      [observeSite base (copyArgumentStates base stack m a p 1) (setupSite linked 1)]
      (copyArgumentStates base stack m a p 2)
    have here : sitePC base (setupSite linked 1) = rawSlot base 30 := by cases linked <;> rfl
    have original : (copyArgumentStates base stack m a p 1).regs.get? .x13 = some a.selector :=
      by
        simp only [copyArgumentStates, stepReg]
        repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
        exact input3
    have current : (copyArgumentStates base stack m a p 1).regs.get? .PC = some (rawSlot base 30) := by simp only [copyArgumentStates, stepReg_pc]
    simpa [copyArgumentStates, setupSite] using assignSelector (show FetchRights linked base (copyArgumentStates base stack m a p 1) from rights 1) current original
  · change LocalReplay linked base (copyArgumentStates base stack m a p 2)
      [observeSite base (copyArgumentStates base stack m a p 2) (setupSite linked 2)]
      (copyArgumentStates base stack m a p 3)
    have here : sitePC base (setupSite linked 2) = rawSlot base 32 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 2) = rawSlot base 36 := by
      have width : (setupSite linked 2).encoding.width = 4 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 2).scalar = .ITYPE (328, .Regidx 0, .Regidx 5, .ADDI) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 2).regs.get? .PC = some (sitePC base (setupSite linked 2)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have one := write_argument (member 2) (show FetchRights linked base (copyArgumentStates base stack m a p 2) from rights 2) current .zero .x5 328 shape rfl
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 3)
      [observeSite base (copyArgumentStates base stack m a p 3) (setupSite linked 3)]
      (copyArgumentStates base stack m a p 4)
    have here : sitePC base (setupSite linked 3) = rawSlot base 36 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 3) = rawSlot base 38 := by
      have width : (setupSite linked 3).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 3).scalar = .STORE (112, .Regidx 5, .Regidx 2, 8) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 3).regs.get? .PC = some (sitePC base (setupSite linked 3)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have pointer : (copyArgumentStates base stack m a p 3).regs.get? .x2 = some stack := by
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact sp
    have value : Gpr.read (copyArgumentStates base stack m a p 3) .x5 = some 328 := by
      change (copyArgumentStates base stack m a p 3).regs.get? .x5 = some 328
      simp only [copyArgumentStates, stepReg_same (dst := .x5) (by decide)]
    have one := write_header (member 3) (show FetchRights linked base (copyArgumentStates base stack m a p 3) from rights 3) current .x5 112 shape value pointer capacityAligned capacity
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 4)
      [observeSite base (copyArgumentStates base stack m a p 4) (setupSite linked 4)]
      (copyArgumentStates base stack m a p 5)
    have here : sitePC base (setupSite linked 4) = rawSlot base 38 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 4) = rawSlot base 40 := by
      have width : (setupSite linked 4).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 4).scalar = .ITYPE (24, .Regidx 0, .Regidx 5, .ADDI) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 4).regs.get? .PC = some (sitePC base (setupSite linked 4)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have one := write_argument (member 4) (show FetchRights linked base (copyArgumentStates base stack m a p 4) from rights 4) current .zero .x5 24 shape rfl
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 5)
      [observeSite base (copyArgumentStates base stack m a p 5) (setupSite linked 5)]
      (copyArgumentStates base stack m a p 6)
    have here : sitePC base (setupSite linked 5) = rawSlot base 40 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 5) = rawSlot base 42 := by
      have width : (setupSite linked 5).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 5).scalar = .STORE (120, .Regidx 5, .Regidx 2, 8) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 5).regs.get? .PC = some (sitePC base (setupSite linked 5)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have pointer : (copyArgumentStates base stack m a p 5).regs.get? .x2 = some stack := by
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact sp
    have value : Gpr.read (copyArgumentStates base stack m a p 5) .x5 = some 24 := by
      change (copyArgumentStates base stack m a p 5).regs.get? .x5 = some 24
      simp only [copyArgumentStates, stepReg_same (dst := .x5) (by decide)]
    have one := write_header (member 5) (show FetchRights linked base (copyArgumentStates base stack m a p 5) from rights 5) current .x5 120 shape value pointer offsetAligned offset
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 6)
      [observeSite base (copyArgumentStates base stack m a p 6) (setupSite linked 6)]
      (copyArgumentStates base stack m a p 7)
    have here : sitePC base (setupSite linked 6) = rawSlot base 42 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 6) = rawSlot base 44 := by
      have width : (setupSite linked 6).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 6).scalar = .STORE (128, .Regidx 11, .Regidx 2, 8) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 6).regs.get? .PC = some (sitePC base (setupSite linked 6)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have pointer : (copyArgumentStates base stack m a p 6).regs.get? .x2 = some stack := by
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact sp
    have value : Gpr.read (copyArgumentStates base stack m a p 6) .x11 = some a.length := by
      change (copyArgumentStates base stack m a p 6).regs.get? .x11 = some a.length
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact input1
    have one := write_header (member 6) (show FetchRights linked base (copyArgumentStates base stack m a p 6) from rights 6) current .x11 128 shape value pointer lengthAligned length
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 7)
      [observeSite base (copyArgumentStates base stack m a p 7) (setupSite linked 7)]
      (copyArgumentStates base stack m a p 8)
    have here : sitePC base (setupSite linked 7) = rawSlot base 44 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 7) = rawSlot base 46 := by
      have width : (setupSite linked 7).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 7).scalar = .RTYPE (.Regidx 11, .Regidx 0, .Regidx 12, .ADD) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 7).regs.get? .PC = some (sitePC base (setupSite linked 7)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have value : Gpr.read (copyArgumentStates base stack m a p 7) .x11 = some a.length := by
      change (copyArgumentStates base stack m a p 7).regs.get? .x11 = some a.length
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact input1
    have one := move_argument (member 7) (show FetchRights linked base (copyArgumentStates base stack m a p 7) from rights 7) current .x11 .x12 shape value
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 8)
      [observeSite base (copyArgumentStates base stack m a p 8) (setupSite linked 8)]
      (copyArgumentStates base stack m a p 9)
    have here : sitePC base (setupSite linked 8) = rawSlot base 46 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 8) = rawSlot base 48 := by
      have width : (setupSite linked 8).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 8).scalar = .RTYPE (.Regidx 10, .Regidx 0, .Regidx 11, .ADD) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 8).regs.get? .PC = some (sitePC base (setupSite linked 8)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have value : Gpr.read (copyArgumentStates base stack m a p 8) .x10 = some a.source := by
      change (copyArgumentStates base stack m a p 8).regs.get? .x10 = some a.source
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact input0
    have one := move_argument (member 8) (show FetchRights linked base (copyArgumentStates base stack m a p 8) from rights 8) current .x10 .x11 shape value
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one
  · change LocalReplay linked base (copyArgumentStates base stack m a p 9)
      [observeSite base (copyArgumentStates base stack m a p 9) (setupSite linked 9)]
      (copyArgumentStates base stack m a p 10)
    have here : sitePC base (setupSite linked 9) = rawSlot base 48 := by cases linked <;> rfl
    have there : fallingPC base (setupSite linked 9) = rawSlot base 50 := by
      have width : (setupSite linked 9).encoding.width = 2 := by cases linked <;> rfl
      rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
    have shape : (setupSite linked 9).scalar = .ITYPE (136, .Regidx 2, .Regidx 10, .ADDI) := by cases linked <;> rfl
    have current : (copyArgumentStates base stack m a p 9).regs.get? .PC = some (sitePC base (setupSite linked 9)) := by
      rw [here]
      simp only [copyArgumentStates, stepReg_pc, stepWord_pc]
    have pointer : (copyArgumentStates base stack m a p 9).regs.get? .x2 = some stack := by
      simp only [copyArgumentStates, stepReg, stepWord, word_regs]
      repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [word_regs]
      exact sp
    have one := write_stack_argument (member 9) (show FetchRights linked base (copyArgumentStates base stack m a p 9) from rights 9) current .x10 136 shape pointer
    simpa [argumentState, readyState, there, copyArgumentStates, stepReg, stepWord, Gpr.write] using one

theorem setup_replay {linked : LinkedImage} {base stack : Address} {m : Machine}
    {a : Inputs} {p : HeaderBacking}
    (step : ∀ i : Fin 10, LocalReplay linked base (copyArgumentStates base stack m a p i)
      [observeSite base (copyArgumentStates base stack m a p i) (setupSite linked i)]
      (copyArgumentStates base stack m a p (i.val + 1))) :
    LocalReplay linked base m
      ((List.finRange 10).map fun (i : Fin 10) =>
        observeSite base (copyArgumentStates base stack m a p i) (setupSite linked i))
      (copyArgumentStates base stack m a p 10) := by
  have sites : List.finRange 10 = [0,1,2,3,4,5,6,7,8,9] := by decide
  rw [sites]
  have zero : ((0 : Fin 10) : Nat) = 0 := rfl
  have last : ((9 : Fin 10) : Nat) + 1 = 10 := rfl
  simpa only [zero, last, copyArgumentStates, List.map_cons, List.map_nil, List.singleton_append] using
    (step 0).append ((step 1).append ((step 2).append ((step 3).append ((step 4).append
    ((step 5).append ((step 6).append ((step 7).append ((step 8).append (step 9)))))))))

end Discv5.Hash.RISCV64
