import ImportedProofs.Discv5ReseedX86_64.Memory

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64

attribute [local irreducible] Mem.readSize Mem.writeSize

def storeSlots (base : Val) (mem : Mem) : List (Nat × Val) → Mem
  | [] => mem
  | (offset, value) :: rest =>
    storeSlots base (mem.writeSize .q (base + BitVec.ofNat 64 offset) value) rest

def spills (s : Cpu) : List (Nat × Val) :=
  [(144, s.regs.get .rbx), (136, s.regs.get .rbp), (128, s.regs.get .r12),
   (120, s.regs.get .r13), (112, s.regs.get .r14), (104, s.regs.get .r15)]

def headerWords : List (Nat × Val) := [(0, 88#64), (8, 24#64), (16, 64#64)]

def writes (s : Cpu) : List (Nat × Val) :=
  spills s ++ headerWords ++ (sites s).map (fun (offset, source) => (offset, s.mem.readSize .q source))

theorem staged_writes (s : Cpu) :
    stagedMemory s = storeSlots (locals s) s.mem (writes s) := by
  simp only [stagedMemory,storeSlots,writes,spills,headerWords,sites,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,withHeader,savedMemory,BitVec.add_zero]

theorem storeSlots_read (base : Val) (mem : Mem) (slots : List (Nat × Val)) (rd : Nat)
    (rdBound : rd + 8 ≤ 152)
    (valid : ∀ slot ∈ slots, slot.1 + 8 ≤ 152 ∧
      (slot.1 = rd ∨ rd + 8 ≤ slot.1 ∨ slot.1 + 8 ≤ rd)) :
    (storeSlots base mem slots).readSize .q (base + BitVec.ofNat 64 rd) =
    ((slots.reverse.find? (fun slot => slot.1 == rd)).map Prod.snd).getD
      (mem.readSize .q (base + BitVec.ofNat 64 rd)) := by
  induction slots generalizing mem with
  | nil => rfl
  | cons slot tail ih =>
    rcases slot with ⟨wr, value⟩
    obtain ⟨wrBound, options⟩ := valid (wr, value) (by simp)
    change wr + 8 ≤ 152 at wrBound
    change wr = rd ∨ rd + 8 ≤ wr ∨ wr + 8 ≤ rd at options
    simp only [storeSlots, List.reverse_cons, List.find?_append]
    rw [ih _ (fun slot member => valid slot (List.mem_cons_of_mem _ member))]
    cases matchTail : tail.reverse.find? (fun slot => slot.1 == rd) with
    | some slot => rfl
    | none =>
      rcases options with eq | apart
      · subst wr
        simp [read64_write64]
      · have ne : wr ≠ rd := by omega
        simp [ne, read_word_after_distinct_word mem base value rd wr rdBound wrBound apart]

theorem writesOffsets (s : Cpu) :
    (writes s).map Prod.fst = [144,136,128,120,112,104,0,8,16,24,32,40,48,56,64,72,80] := by
  rfl

theorem writtenWord (s : Cpu) (original : SourceOutside s) (off : Nat)
    (aligned : off % 8 = 0) (bound : off + 8 ≤ 152) :
    (withPayload s).readSize .q (locals s + BitVec.ofNat 64 off) =
      (((writes s).reverse.find? (fun slot => slot.1 == off)).map Prod.snd).getD
        (s.mem.readSize .q (locals s + BitVec.ofNat 64 off)) := by
  rw [payload_original s original, staged_writes]
  apply storeSlots_read _ _ _ _ bound
  intro slot member
  have offsets : slot.1 ∈ (writes s).map Prod.fst := List.mem_map_of_mem member
  rw [writesOffsets] at offsets
  have valid : ∀ offset ∈ [144,136,128,120,112,104,0,8,16,24,32,40,48,56,64,72,80],
      offset + 8 ≤ 152 ∧ offset % 8 = 0 := by decide
  have h := valid slot.1 offsets
  exact ⟨h.1, by omega⟩

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64

theorem byte_of_word (m : Mem) (p : Val) (j : Fin 8) :
    (m.readSize .q p).extractLsb' (8 * j.val) 8 = m.read (p + BitVec.ofNat 64 j.val) := by
  rw [byteView_read64]
  obtain ⟨j, hj⟩ := j
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Arm64.Memory.read64, byteView_read, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  interval_cases j <;> interval_cases i <;> simp (config := { decide := true })

end Discv5.Reseed.X86_64
