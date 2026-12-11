import ImportedProofs.Discv5RandomX86_64.Entry

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (privateStack originalReturn locals childStack own_base_nat local_base_nat child_stack_nat valid_within
   geometry return_base read_word_congr local_write_outside storeSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

attribute [local irreducible] Mem.readSize Mem.writeSize
set_option maxHeartbeats 2000000

theorem slot_frame (base : Val) (m : Mem) (slots : List (Nat × Val)) (p : Val)
    (outside : 152 ≤ (p - base).toNat) (layout : ∀ slot ∈ slots, slot.1 + 8 ≤ 152) :
    (storeSlots base m slots).read p = m.read p := by
  induction slots generalizing m with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨off,value⟩ := slot
    simp only [storeSlots]
    rw [ih _ (fun s h => layout s (List.mem_cons_of_mem _ h))]
    exact local_write_outside _ _ _ _ _ (layout (off,value) (by simp)) outside

theorem child_frame {base sha d authority orig s}
    (entry : Entry base sha d orig authority) (live : s.ms = none)
    (sp : stack s = locals orig) (state : s.regs.get .rbx = orig.regs.get .rdi)
    (p : Val) (notStack : ¬ (privateStack orig).Contains p)
    (notCount : ¬ (countState orig).Contains p) :
    (childEntry base sha s).mem.read p = s.mem.read p := by
  have geo := geometry orig entry.stackBelow
  have original := source_outside entry sp state
  have count : counter s = (countState orig).base := by simp [counter,countState,state]
  change ((prepared s).mem.writeSize .q (stack s - 8#64) _).read p = _
  rw [prepared_memory s live, read_after_other_word, read_after_other_word, payload_words s original]
  · apply slot_frame
    · rw [sp]
      exact caller_outside_delta ⟨locals orig,152⟩ geo.localValid _
        (fun here => notStack (geo.localInside.contained _ here))
    · intro slot member
      have known : slot.1 ∈ [0,8,16,24,32,40,48,56] := List.mem_map_of_mem (f := Prod.fst) member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at known
      rcases known with h | h | h | h | h | h | h | h <;> omega
  · intro j eq
    apply notCount
    rw [eq,count]
    exact caller_region_contains_offset _ entry.countValid _ j.isLt
  · intro j eq
    apply notStack
    rw [eq,sp]
    exact geo.returnInside.contained _
      (caller_region_contains_offset ⟨childStack orig,8⟩ geo.returnValid _ j.isLt)

theorem call_words (base sha : Val) (s : Cpu) (live : s.ms = none)
    (outside : SourcesOutside s) :
    let c := childEntry base sha s
    c.mem.readSize .q (c.regs.get .rdi) = 64#64 ∧
    headerOffset c = 24#64 ∧ (headerLength c).toNat = (message s).bytes.size := by
  obtain ⟨_,_,_,input,_⟩ := child_regs base sha s live
  obtain ⟨size,off,len⟩ := staged_input_words s outside
  simp only [headerOffset,headerLength,input,message_size]
  refine ⟨?_, (child_input_word base sha s live outside 8 (by decide)).trans off, ?_⟩
  · have word := child_input_word base sha s live outside 0 (by decide)
    change (childEntry base sha s).mem.readSize .q (stack s + 0#64) =
      (payload s).readSize .q (stack s + 0#64) at word
    rw [BitVec.add_zero] at word
    exact word.trans size
  · change ((childEntry base sha s).mem.readSize .q (stack s + 16#64)).toNat = 40
    rw [child_input_word base sha s live outside 16 (by decide), len]
    decide

theorem call_byte (base sha : Val) (s : Cpu) (live : s.ms = none)
    (outside : SourcesOutside s) (i : Fin (message s).bytes.size) :
    let c := childEntry base sha s
    c.mem.read (c.regs.get .rdi + BitVec.ofNat 64 ((message s).offset + i.val)) =
      ((message s).bytes.get! i.val).toBitVec := by
  obtain ⟨_,_,_,input,_⟩ := child_regs base sha s live
  have fits : i.val < 40 := (message_size s) ▸ i.isLt
  dsimp only
  rw [input, message_bytes]
  change (childEntry base sha s).mem.read (stack s + BitVec.ofNat 64 (24 + i.val)) = _
  rw [child_payload_read base sha s live outside _ (by omega), staged_message_byte s outside _ fits]

end Discv5.Random.X86_64
