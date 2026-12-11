import ImportedProofs.Discv5ReseedRISCV64.Registers
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame
import Mathlib.Tactic.IntervalCases

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000
attribute [local irreducible] saveOps headerOps keyOps copyArgs

def setupMemory (s : CPU) : Memory :=
  (prefixState s).mem

def wordValues (s : CPU) : List (Nat × Addr) :=
  [(112,88), (120,24), (128,64)] ++
    ([0,8,16,24] : List Nat).map (fun i =>
      (136 + i, s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + i))))

def initialStackSeparate (s : CPU) : Prop :=
  ∀ d < 208, ∀ k < 32,
    frame s + BitVec.ofNat 64 d ≠ s.reg 10 + BitVec.ofNat 64 (112 + k)

theorem keep_write64 (s : CPU) (apart : initialStackSeparate s)
    (m : Memory) (slot : Nat) (localFit : slot + 8 ≤ 208) (v : Addr)
    (off : Nat) (fromKey : off + 8 ≤ 32) :
    (m.write64 (frame s + BitVec.ofNat 64 slot) v).read64
      (s.reg 10 + BitVec.ofNat 64 (112 + off)) =
    m.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) := by
  apply read64_write64_apart
  intro i j eq
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    Nat.add_assoc] at eq
  have := i.isLt
  have := j.isLt
  exact apart _ (by omega) _ (by omega) eq.symm

theorem save_reads_key (s : CPU) (apart : initialStackSeparate s)
    (off : Nat) (inside : off + 8 ≤ 32) :
    (savedMemory s).read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) =
      s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) := by
  have valid : ∀ a ∈ saveLocations, a.2 + 8 ≤ 208 := by decide +kernel
  have fold (l : List (Reg × Nat)) (m : Memory) (fits : ∀ a ∈ l, a.2 + 8 ≤ 208) :
      (l.foldl (wordFold (frame s) s.reg) m).read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) =
      m.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) := by
    induction l generalizing m with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun other h => fits other (List.mem_cons_of_mem _ h))]
      exact keep_write64 s apart m a.2 (fits a List.mem_cons_self) (s.reg a.1) off inside
  exact fold _ _ valid

theorem copyWord_register (s : CPU) (i : Nat) (r : Reg) (nz : r ≠ 0) (scratch : r ≠ 5) :
    (copyWord s i).reg r = s.reg r := by
  change (s.put 5 _).reg r = _
  simp only [reg_put, if_neg nz, if_neg scratch]

theorem key_fold_memory (s state : CPU) (apart : initialStackSeparate s)
    (stack : state.reg 2 = frame s) (keyPointer : state.reg 9 = s.reg 10)
    (keyStill : ∀ off, off + 8 ≤ 32 →
      state.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) =
        s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)))
    (offsets : List Nat) (valid : ∀ off ∈ offsets, off + 8 ≤ 32) :
    (offsets.foldl copyWord state).mem =
      offsets.foldl (fun ram i => ram.write64 (frame s + BitVec.ofNat 64 (136 + i))
        (s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + i)))) state.mem := by
  induction offsets generalizing state with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    have one : (copyWord state i).mem = state.mem.write64 (frame s + BitVec.ofNat 64 (136 + i))
        (s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + i))) := by
      change state.mem.write64 (state.reg 2 + BitVec.ofNat 64 (136 + i))
          (state.mem.read64 (state.reg 9 + BitVec.ofNat 64 (112 + i))) = _
      rw [stack, keyPointer, keyStill _ (valid _ List.mem_cons_self)]
    rw [ih (copyWord state i) ?_ ?_ ?_ (fun off h => valid off (List.mem_cons_of_mem _ h)), one]
    · exact (copyWord_register _ _ _ (by decide) (by decide)).trans stack
    · exact (copyWord_register _ _ _ (by decide) (by decide)).trans keyPointer
    · intro off range
      rw [one, keep_write64 s apart _ _ (by have := valid i List.mem_cons_self; omega) _ _ range]
      exact keyStill off range

theorem headerValues (s : CPU) :
    (run headerOps (run saveOps s)).mem =
      ([(112,88), (120,24), (128,64)] : List (Nat × Addr)).foldl
        (fun ram (off,v) => ram.write64 (frame s + BitVec.ofNat 64 off) v) (savedMemory s) := by
  have frameReg : (run saveOps s).reg 2 = frame s := by
    rw [reg_save]
    simp (config := {decide := true}) only [reg_put, if_true, if_false]
  have saved := congrArg CPU.mem (save_effect s)
  have prior := congrArg CPU.mem (header_effect (run saveOps s))
  change (run headerOps (run saveOps s)).mem = _ at prior ⊢
  rw [prior]
  change (((run saveOps s).mem.write64 ((run saveOps s).reg 2 + 112#64) 88#64).write64
    ((run saveOps s).reg 2 + 120#64) 24#64).write64 ((run saveOps s).reg 2 + 128#64) 64#64 = _
  change (run saveOps s).mem = savedMemory s at saved
  rw [saved, frameReg]
  rfl

theorem suffix_word (stack : Addr) (target : Nat) (value : Addr)
    (plan : List (Nat × Addr)) (m : Memory)
    (known : m.read64 (stack + BitVec.ofNat 64 target) = value)
    (apart : ∀ write ∈ plan,
      (target + 8 ≤ write.1 ∨ write.1 + 8 ≤ target) ∧ (target + 8 < 2^64 ∧ write.1 + 8 < 2^64)) :
    (plan.foldl (fun ram (off,v) => ram.write64 (stack + BitVec.ofNat 64 off) v) m).read64
      (stack + BitVec.ofNat 64 target) = value := by
  induction plan generalizing m with
  | nil => exact known
  | cons head tail ih =>
    rw [List.foldl_cons]
    obtain ⟨separated, fits⟩ := apart head List.mem_cons_self
    exact ih _ ((write64_keeps_slot m stack target head.1 head.2 separated fits).trans known)
      (fun w h => apart w (List.mem_cons_of_mem _ h))

theorem setup_memory (s : CPU) (apart : initialStackSeparate s) :
    setupMemory s = (wordValues s).foldl
      (fun ram (off, value) => ram.write64 (frame s + BitVec.ofNat 64 off) value) (savedMemory s) := by
  have copyNoMem (t : CPU) : (run copyArgs t).mem = t.mem := by
    have same := congrArg CPU.mem (copy_args t)
    exact same
  unfold setupMemory prefixState
  rw [prefix_opcodes, run_append (saveOps ++ headerOps ++ keyOps) copyArgs, copyNoMem,
    run_append (saveOps ++ headerOps) keyOps, run_append saveOps headerOps, key_effect]
  let header := run headerOps (run saveOps s)
  have headerSP : header.reg 2 = frame s := by
    change (run headerOps (run saveOps s)).reg 2 = _
    rw [header_registers]
    simp (config := {decide := true}) only [reg_put, if_false, reg_save, if_true]
  have headerKey : header.reg 9 = s.reg 10 := by
    change (run headerOps (run saveOps s)).reg 9 = _
    rw [header_registers]
    simp (config := {decide := true}) only [reg_put, if_false, reg_save, if_true]
  have keyOriginal (off : Nat) (inside : off + 8 ≤ 32) :
      header.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) =
        s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + off)) := by
    change (run headerOps (run saveOps s)).mem.read64 _ = _
    rw [headerValues]
    change (((savedMemory s).write64 (frame s + BitVec.ofNat 64 112) (88 : Addr)).write64
      (frame s + BitVec.ofNat 64 120) (24 : Addr) |>.write64
        (frame s + BitVec.ofNat 64 128) (64 : Addr)).read64 _ = _
    rw [keep_write64 s apart _ _ (by decide) _ off inside,
      keep_write64 s apart _ _ (by decide) _ off inside,
      keep_write64 s apart _ _ (by decide) _ off inside]
    exact save_reads_key s apart off inside
  have offsets : ∀ off ∈ ([0,8,16,24] : List Nat), off + 8 ≤ 32 := by decide +kernel
  change ([0,8,16,24].foldl copyWord header).mem = _
  rw [key_fold_memory s header apart headerSP headerKey keyOriginal _ offsets]
  unfold wordValues
  rw [List.foldl_append, List.foldl_map]
  exact congrArg (fun m => ([0,8,16,24] : List Nat).foldl
    (fun ram i => ram.write64 (frame s + BitVec.ofNat 64 (136 + i))
      (s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + i)))) m) (headerValues s)


theorem header_slot {s : CPU} (apart : initialStackSeparate s)
    {o : Nat} {v : Addr}
    (known : (o,v) ∈ ([(112,88),(120,24),(128,64)] : List (Nat × Addr))) :
    (setupMemory s).read64 (frame s + BitVec.ofNat 64 o) = v := by
  rw [setup_memory s apart]
  have fit : o + 8 ≤ 136 := by
    have each : ∀ a ∈ ([(112,88),(120,24),(128,64)] : List (Nat × Addr)), a.1 + 8 ≤ 136 := by decide +kernel
    exact each _ known
  unfold wordValues
  rw [List.foldl_append]
  apply suffix_word _ _ _ _ _
  · let m := savedMemory s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with first | second | third
    · have off := congrArg Prod.fst first
      have value := congrArg Prod.snd first
      change o = 112 at off
      subst o
      change v = 88 at value
      subst v
      apply suffix_word (frame s) 112 _ [(120,24),(128,64)] (m.write64 (frame s + BitVec.ofNat 64 112) (88 : Addr))
      · exact read64_write64 _ _ _
      · decide +kernel
    · have off := congrArg Prod.fst second
      have value := congrArg Prod.snd second
      change o = 120 at off
      subst o
      change v = 24 at value
      subst v
      apply suffix_word (frame s) 120 _ [(128,64)]
        ((m.write64 (frame s + BitVec.ofNat 64 112) (88 : Addr)).write64 (frame s + BitVec.ofNat 64 120) (24 : Addr))
      · exact read64_write64 _ _ _
      · decide +kernel
    · have off := congrArg Prod.fst third
      have value := congrArg Prod.snd third
      change o = 128 at off
      subst o
      change v = 64 at value
      subst v
      exact read64_write64 _ _ _
  · intro write seen
    obtain ⟨i, member, eq⟩ := List.mem_map.mp seen
    rw [← eq]
    have lower : ∀ i ∈ ([0,8,16,24] : List Nat), 136 + i + 8 < 2^64 := by decide +kernel
    exact ⟨.inl (by omega), by omega, lower i member⟩

theorem setup_saved_slot {s : CPU} (apart : initialStackSeparate s)
    {slot : Reg × Nat} (member : slot ∈ saveLocations) :
    (setupMemory s).read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  rw [setup_memory s apart]
  apply suffix_word _ _ _ _ _ (saved_slot s slot member)
  intro write seen
  have endSlot : slot.2 + 8 ≤ 104 := by
    have all : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 104 := by decide +kernel
    exact all slot member
  simp only [wordValues, List.mem_append] at seen
  rcases seen with heads | pieces
  · have all : ∀ write ∈ ([(112,88),(120,24),(128,64)] : List (Nat × Addr)),
        112 ≤ write.1 ∧ write.1 + 8 < 2^64 := by decide +kernel
    have bound := all write heads
    exact ⟨.inl (by omega), by omega, bound.2⟩
  · obtain ⟨i, has, eq⟩ := List.mem_map.mp pieces
    rw [← eq]
    have all : ∀ i ∈ ([0,8,16,24] : List Nat), 136 + i + 8 < 2^64 := by decide +kernel
    exact ⟨.inl (by omega), by omega, all i has⟩


theorem read64_byte (mem : Memory) (a : Addr) (k : Fin 8) :
    (mem.read64 a).extractLsb' (8 * k.val) 8 = mem.read8 (a + BitVec.ofNat 64 k.val) := by
  obtain ⟨k, hk⟩ := k
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases k <;> interval_cases i <;>
    simp only [Arm64.Memory.read64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  all_goals simp (config := {decide := true})

theorem exact_key_words (s : CPU) (apart : initialStackSeparate s)
    (k : Nat) (valid : k ∈ ([0,8,16,24] : List Nat)) :
    (setupMemory s).read64 (frame s + BitVec.ofNat 64 (136 + k)) =
      s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + k)) := by
  rw [setup_memory s apart]
  let w := fun i : Nat => s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (112 + i))
  let writes := fun (xs : List Nat) => xs.map (fun i => (136 + i, w i))
  rw [wordValues, List.foldl_append]
  let m := ([(112,88),(120,24),(128,64)] : List (Nat × Addr)).foldl
    (fun ram (off,v) => ram.write64 (frame s + BitVec.ofNat 64 off) v) (savedMemory s)
  change ((writes [0,8,16,24]).foldl _ m).read64 _ = w k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl
  · apply suffix_word _ 136 _ (writes [8,16,24]) (m.write64 (frame s + BitVec.ofNat 64 136) (w 0))
    · exact read64_write64 _ _ _
    · intro slot found
      obtain ⟨i, member, eq⟩ := List.mem_map.mp found
      rw [← eq]
      have bounds : ∀ i ∈ ([8,16,24] : List Nat), 144 ≤ 136 + i ∧ 136 + i + 8 < 2^64 := by decide +kernel
      exact ⟨.inl (bounds i member).1, by decide, (bounds i member).2⟩
  · let phase := m.write64 (frame s + BitVec.ofNat 64 136) (w 0)
    apply suffix_word _ 144 _ (writes [16,24]) (phase.write64 (frame s + BitVec.ofNat 64 144) (w 8))
    · exact read64_write64 _ _ _
    · intro slot found
      obtain ⟨i, member, eq⟩ := List.mem_map.mp found
      rw [← eq]
      have bounds : ∀ i ∈ ([16,24] : List Nat), 152 ≤ 136 + i ∧ 136 + i + 8 < 2^64 := by decide +kernel
      exact ⟨.inl (bounds i member).1, by decide, (bounds i member).2⟩
  · let phase := (m.write64 (frame s + BitVec.ofNat 64 136) (w 0)).write64
      (frame s + BitVec.ofNat 64 144) (w 8)
    apply suffix_word _ 152 _ (writes [24]) (phase.write64 (frame s + BitVec.ofNat 64 152) (w 16))
    · exact read64_write64 _ _ _
    · intro slot found
      obtain ⟨i, member, eq⟩ := List.mem_map.mp found
      rw [← eq]
      have bounds : ∀ i ∈ ([24] : List Nat), 160 ≤ 136 + i ∧ 136 + i + 8 < 2^64 := by decide +kernel
      exact ⟨.inl (bounds i member).1, by decide, (bounds i member).2⟩
  · exact read64_write64 _ _ _

theorem exact_key_bytes (s : CPU) (apart : initialStackSeparate s) (i : Fin 32) :
    (setupMemory s).read8 (frame s + BitVec.ofNat 64 (136 + i.val)) =
      s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + i.val)) := by
  have limit := i.isLt
  let start := i.val / 8 * 8
  let offset : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have valid : start ∈ ([0,8,16,24] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    dsimp [start]
    omega
  have whole := congrArg (fun w : Addr => w.extractLsb' (8 * offset.val) 8)
    (exact_key_words s apart start valid)
  dsimp only [] at whole
  rw [read64_byte, read64_byte] at whole
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    Nat.add_assoc, Nat.add_assoc] at whole
  have split : start + offset.val = i.val := by dsimp [start, offset]; omega
  rw [split] at whole
  exact whole


end Discv5.Reseed.RISCV64
