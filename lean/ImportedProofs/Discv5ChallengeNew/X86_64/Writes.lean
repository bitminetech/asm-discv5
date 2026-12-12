import ImportedProofs.Discv5ChallengeNew.X86_64.Schedule

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

def KeepsExcept (areas : List Region) (before after : Mem) : Prop :=
  ∀ p, ¬InRegions areas p → after.read p = before.read p

theorem KeepsExcept.append {areas later : List Region} {start middle finish : Mem}
    (first : KeepsExcept areas start middle) (last : KeepsExcept later middle finish) :
    KeepsExcept (areas ++ later) start finish := by
  intro p outside
  have left : ¬InRegions areas p := fun ⟨r, mem, hit⟩ => outside ⟨r, List.mem_append_left _ mem, hit⟩
  have right : ¬InRegions later p := fun ⟨r, mem, hit⟩ => outside ⟨r, List.mem_append_right _ mem, hit⟩
  exact (last p right).trans (first p left)

theorem KeepsExcept.word {areas : List Region} {start finish : Mem}
    (kept : KeepsExcept areas start finish) (base : Val)
    (outside : ∀ i < 8, ¬InRegions areas (base + BitVec.ofNat 64 i)) :
    finish.readSize .q base = start.readSize .q base :=
  read_word_congr _ _ _ (fun i h => kept _ (outside i h))

theorem plain_memory (program : List Plain) (v : Cpu) (live : v.ms = none) :
    (executeLinear (program.map Plain.instruction) v).mem = v.mem := by
  induction program generalizing v with
  | nil => rfl
  | cons form rest ih =>
    have stepLive := (form.retired v live).2.1
    have stepMem : (step form.instruction v).mem = v.mem := by
      cases form <;> simp [Plain.instruction, step_move, step_pointer, step_literal, step_reserve,
        step_release, step_increment, step_protocolSource, live]
    exact (ih _ stepLive).trans stepMem

theorem word_write_frame (m : Mem) (base : Val) (n : Nat) (value : Val) (sz : Size)
    (bound : sz.bytes = n) (fit : (⟨base, n⟩ : Region).Valid) :
    KeepsExcept [⟨base, n⟩] m (m.writeSize sz base value) := by
  intro p outside
  unfold Mem.writeSize
  apply Discv5.Bucket.X86_64.writeN_outside
  intro j h place
  apply outside
  refine ⟨⟨base,n⟩, by simp, ?_⟩
  exact place ▸ caller_region_contains_offset _ fit j (bound ▸ h)

theorem enter_write {s v : Cpu} {sha d a} (entry : Entry s sha d a) (stack : v.regs.rsp = s.regs.rsp - 56#64)
    (destination : Val) :
    KeepsExcept [callSlot s] v.mem (enterChild v destination).mem := by
  have sp : v.regs.rsp - 8#64 = (callSlot s).base := by
    rw [stack]
    unfold callSlot
    dsimp only
    bv_omega
  change KeepsExcept [callSlot s] v.mem (v.mem.writeSize .q (v.regs.rsp - 8#64) (v.rip + 5#64))
  rw [sp]
  exact word_write_frame _ _ 8 _ .q rfl (call_slot_valid entry)

theorem copy_write {site : CopySite} {s u t : Cpu} {sha d a events}
    (entry : Entry s sha d a) (call : CopyCall site s u) (run : Copy.X86_64.Completed u t events) :
    KeepsExcept [site.destination s] u.mem t.mem := by
  have frame := (_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ (copy_entry entry call) run).2
  intro p outside
  apply frame p
  rw [call.destination_eq]
  exact fun inside => outside ⟨site.destination s, by simp, by cases site <;> exact inside⟩

theorem draw_write {site : DrawSite} {s u t : Cpu} {sha d a events}
    (entry : Entry s sha d a) (call : RandomCall site s u)
    (run : Random.X86_64.Completed (randomBase s.rip) sha d a u t events) :
    KeepsExcept [randomStack s, counterBytes s, site.destination s] u.mem t.mem := by
  have frame := (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ (random_entry entry call) run).1
  intro p outside
  apply frame p
  · rw [call.stack_eq]
    exact fun inside => outside ⟨randomStack s, by simp, inside⟩
  · rw [call.counter_eq]
    exact fun inside => outside ⟨counterBytes s, by simp, inside⟩
  · rw [call.output_eq]
    exact fun inside => outside ⟨site.destination s, by simp, inside⟩

theorem find_write {s u t : Cpu} {sha d a events} (entry : Entry s sha d a) (call : FindCall s u)
    (run : NodeFind.X86_64.Completed u t events) :
    KeepsExcept [findStack s] u.mem t.mem := by
  have frame := (_root_.X86_64.discv5_node_find.equal.memorySafety _ _ _ _ (find_entry entry call) run).2
  intro p outside
  apply frame p
  rw [call.stack]
  exact fun inside => outside ⟨findStack s, by simp, inside⟩

theorem store_write {s u t : Cpu} {sha d a events} (entry : Entry s sha d a) (call : StoreCall s u)
    (run : StoreBE.X86_64.Call (storeBase s.rip) u t events) :
    KeepsExcept [sequenceBytes s] u.mem t.mem := by
  have frame := (_root_.X86_64.discv5_store_be.equal.memorySafety _ _ _ _ (store_entry entry call) run).2.2.2
  intro p outside
  apply frame p
  rw [call.output_eq]
  exact fun inside => outside ⟨sequenceBytes s, by simp, inside⟩

theorem FitsSlot {s : Cpu} {sha d a} (entry : Entry s sha d a) (offset width : Nat)
    (positive : 0 < width) (bound : offset + width ≤ 135) :
    (part (writtenSlot s) offset width).Valid :=
  part_valid (written_slot_valid entry) (by change offset < 135; omega) bound

theorem clock_write {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 66) (work : KeptWork s v) :
    KeepsExcept [timestampBytes s] v.mem (executeLinear prepareDraw v).mem := by
  have mem := (draw_arguments v phase.live).2.2.2.2.2.2.2.2.1
  rw [mem]
  change KeepsExcept [timestampBytes s] v.mem
    (v.mem.writeSize .q (v.regs.rbx + 64#64) (v.mem.readSize .q (v.regs.r15 + 24#64) + 1#64))
  rw [work.slot]
  exact word_write_frame _ _ _ _ .q rfl (FitsSlot entry 64 8 (by decide) (by decide))

theorem header_mem {s v : Cpu} (live : v.ms = none) (addr : v.regs.rax = challenge s + 94#64) :
    (executeLinear nonceCopy v).mem = ((v.mem.writeSize .b (challenge s + 94#64) 0#64).writeSize
      .b (challenge s + 95#64) 1#64).writeSize .b (challenge s + 96#64) 1#64 := by
  have eq := (prepare_nonce v live).2.2.1
  change (executeLinear nonceCopy v).mem = ((v.mem.writeSize .b v.regs.rax 0#64).writeSize
    .b (v.regs.rax + 1#64) 1#64).writeSize .b (v.regs.rax + 2#64) 1#64 at eq
  simpa [addr, BitVec.add_assoc] using eq

theorem auth_mem {s v : Cpu} (live : v.ms = none) (addr : v.regs.rax = challenge s + 109#64) :
    (executeLinear secondDraw v).mem = (v.mem.writeSize .b (challenge s + 109#64) 0#64).writeSize
      .b (challenge s + 110#64) 24#64 := by
  have eq := (prepare_second_draw v live).2.2.1
  change (executeLinear secondDraw v).mem = (v.mem.writeSize .b v.regs.rax 0#64).writeSize
    .b (v.regs.rax + 1#64) 24#64 at eq
  simpa [addr, BitVec.add_assoc] using eq

def headerWrites (s : Cpu) : List Region :=
  [part (writtenSlot s) 94 1, part (writtenSlot s) 95 1, part (writtenSlot s) 96 1]

def authWrites (s : Cpu) : List Region :=
  [part (writtenSlot s) 109 1, part (writtenSlot s) 110 1]

theorem header_write {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (live : v.ms = none) (addr : v.regs.rax = challenge s + 94#64) :
    KeepsExcept (headerWrites s) v.mem (executeLinear nonceCopy v).mem := by
  rw [header_mem live addr]
  have first := word_write_frame v.mem _ 1 0#64 .b rfl (FitsSlot entry 94 1 (by decide) (by decide))
  have next := word_write_frame (v.mem.writeSize .b (challenge s + 94#64) 0#64) _ 1 1#64 .b rfl (FitsSlot entry 95 1 (by decide) (by decide))
  have last := word_write_frame ((v.mem.writeSize .b (challenge s + 94#64) 0#64).writeSize
    .b (challenge s + 95#64) 1#64) _ 1 1#64 .b rfl (FitsSlot entry 96 1 (by decide) (by decide))
  exact (first.append next).append last

theorem auth_write {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (live : v.ms = none) (addr : v.regs.rax = challenge s + 109#64) :
    KeepsExcept (authWrites s) v.mem (executeLinear secondDraw v).mem := by
  rw [auth_mem live addr]
  have first := word_write_frame v.mem _ 1 0#64 .b rfl (FitsSlot entry 109 1 (by decide) (by decide))
  have next := word_write_frame (v.mem.writeSize .b (challenge s + 109#64) 0#64) _ 1 24#64 .b rfl (FitsSlot entry 110 1 (by decide) (by decide))
  exact first.append next

end Discv5.ChallengeNew.X86_64
