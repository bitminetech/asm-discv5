import ImportedProofs.Discv5RandomX86_64.Bytes

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (locals privateStack geometry read_word_congr
  savedMemory spills storeSlots storeSlots_read)
open Discv5.Copy.X86_64 (readBytes readBytes_length writeBytes_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
attribute [local irreducible] Mem.readSize Mem.writeSize

theorem spill_value (s : Cpu) (i : Fin 6) :
    (savedMemory s).readSize .q (locals s + BitVec.ofNat 64 (144 - 8*i.val)) =
      s.regs.get (savedReg i) := by
  have initial : savedMemory s = storeSlots (locals s) s.mem (spills s) := rfl
  rw [initial,storeSlots_read]
  · obtain ⟨i,bound⟩ := i
    interval_cases i <;> rfl
  · have bound := i.isLt; omega
  · intro slot mem
    have known : slot.1 ∈ (spills s).map Prod.fst := List.mem_map_of_mem mem
    have wide : ∀ x ∈ [144,136,128,120,112,104], x + 8 ≤ 152 ∧ x % 8 = 0 := by decide
    obtain ⟨bounds,aligned⟩ := wide _ known
    have lo := i.isLt
    exact ⟨bounds,by omega⟩

theorem Iteration.spill {base sha d authority orig s digest next consumed events}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (iter : Iteration base sha d authority orig s digest next consumed events)
    (off : Nat) (start : 104 ≤ off) (endBefore : off + 8 ≤ 152) :
    next.mem.readSize .q (locals orig + BitVec.ofNat 64 off) =
      s.mem.readSize .q (locals orig + BitVec.ofNat 64 off) := by
  have target : canonical (s.rip + 145#64) = true := by
    rw [loop.pc,BitVec.add_assoc]
    exact public_pc entry 168 (by decide)
  have checked := test_result s loop.live target
  let t := testResult s
  have tLive : t.ms = none := by rw [show t = _ from checked]; exact loop.live
  have tSP : stack t = locals orig := by rw [show t = _ from checked]; exact loop.stackAt
  have tState : t.regs.get .rbx = orig.regs.get .rdi := by rw [show t = _ from checked]; exact loop.statePtr
  have tMem : t.mem = s.mem := by rw [show t = _ from checked]; rfl
  have tCounter : counter t = (countState orig).base := by simp [counter,countState,tState]
  have geo := geometry orig entry.stackBelow
  have localNat := Discv5.Reseed.X86_64.local_base_nat orig entry.stackBelow
  have boundSP := (orig.regs.get .rsp).isLt
  have addLocal (i : Nat) (fits : i ≤ 152) :
      (locals orig + BitVec.ofNat 64 i).toNat = (locals orig).toNat + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have slotStable : next.mem.readSize .q (locals orig + BitVec.ofNat 64 off) =
      (payload t).readSize .q (locals orig + BitVec.ofNat 64 off) := by
    apply read_word_congr
    intro j hj
    let p := locals orig + BitVec.ofNat 64 off + BitVec.ofNat 64 j
    have pNat : p.toNat = (locals orig).toNat + (off+j) := by
      unfold p
      rw [at_offset,addLocal _ (by omega)]
    have onStack : (privateStack orig).Contains p := by
      apply geo.localInside.contained
      unfold p
      rw [at_offset]
      exact caller_region_contains_offset _ geo.localValid _ (by change off + j < 152; omega)
    have separateOutput (i : Nat)
        (fits : i < (readBytes digest.mem (stack digest + 64#64) (chunk s)).length) :
        p ≠ s.regs.get .rbp + BitVec.ofNat 64 i := by
      rw [readBytes_length] at fits
      intro eq
      exact entry.separateStackOutput p ⟨onStack,eq ▸ output_byte_available entry loop.dst loop.left i fits⟩
    rw [iter.exactCopy,writeBytes_frame _ _ _ _ separateOutput]
    have shaResult := iter.child.result
    obtain ⟨_,_,atStack,_,atOutput⟩ := child_regs base sha t tLive
    have baseChild : frameBase (childEntry base sha t) = (privateStack orig).base := by
      unfold frameBase
      rw [atStack,tSP,locals,BitVec.sub_sub,BitVec.sub_sub]
      rfl
    rw [shaResult.frame p]
    · change (((prepared t).mem).writeSize .q (stack t - 8#64) _).read p = _
      rw [prepared_memory t tLive,read_after_other_word,read_after_other_word]
      · intro i eq
        apply entry.separateStackCount p
        refine ⟨onStack,?_⟩
        rw [eq,tCounter]
        exact caller_region_contains_offset _ entry.countValid _ i.isLt
      · intro i eq
        have there : (Region.mk (Discv5.Reseed.X86_64.childStack orig) 8).Contains p := by
          rw [eq,tSP]
          exact caller_region_contains_offset _ geo.returnValid _ i.isLt
        have other := Discv5.Reseed.X86_64.child_stack_nat orig entry.stackBelow
        change _ ∧ p.toNat < (Discv5.Reseed.X86_64.childStack orig).toNat + 8 at there
        omega
    · intro near
      rw [outputRegion,atOutput,tSP] at near
      have dest := addLocal 64 (by decide)
      change _ ∧ p.toNat < (locals orig + BitVec.ofNat 64 64).toNat + 32 at near
      omega
    · intro near
      rw [stackRegion,baseChild] at near
      have other := Discv5.Reseed.X86_64.own_base_nat orig entry.stackBelow
      have low := entry.stackBelow
      change _ ∧ p.toNat < (privateStack orig).base.toNat + 512 at near
      omega
  rw [slotStable,payload_words t (source_outside entry tSP tState),tSP,storeSlots_read _ _ _ _ endBefore]
  · have noMatch : ((stagedWords t).reverse.find? (fun slot => slot.1 == off)) = none := by
      apply List.find?_eq_none.mpr
      intro slot member
      have seen := List.mem_reverse.mp member
      have offsets : slot.1 ∈ (stagedWords t).map Prod.fst := List.mem_map_of_mem seen
      change slot.1 ∈ [0,8,16,24,32,40,48,56] at offsets
      simp only [List.mem_cons,List.not_mem_nil,or_false] at offsets
      have notOff : slot.1 ≠ off := by rcases offsets with h | h | h | h | h | h | h | h <;> omega
      simp [notOff]
    rw [noMatch,tMem]
    rfl
  · intro slot member
    have offsets : slot.1 ∈ (stagedWords t).map Prod.fst := List.mem_map_of_mem member
    change slot.1 ∈ [0,8,16,24,32,40,48,56] at offsets
    simp only [List.mem_cons,List.not_mem_nil,or_false] at offsets
    rcases offsets with h | h | h | h | h | h | h | h <;> exact ⟨by omega,Or.inr (Or.inr (by omega))⟩

end Discv5.Random.X86_64
