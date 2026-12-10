import Proofs.Discv5SessionPutX86_64Select
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline

def FindUntouched (s : Cpu) (q : Address) : Prop :=
  SpillApart s q ∧ ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q

theorem find_final_read (s t : Cpu) (q : Address)
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) t.mem)
    (apart : FindUntouched s q) : t.mem.read q = s.mem.read q := by
  rw [frame q apart.2]
  exact find_input_read_away s q apart.1

theorem find_final_word (s t : Cpu) (q : Address)
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) t.mem)
    (apart : ∀ i < 8, FindUntouched s (q + BitVec.ofNat 64 i)) :
    t.mem.readSize .q q = s.mem.readSize .q q := by
  unfold Mem.readSize
  apply Discv5.IPLAN.X86_64.readN_eq
  intro i hi
  exact find_final_read s t _ frame (apart i hi)

theorem find_final_parent_image (s t : Cpu)
    (loaded : ImageLoaded s.rip s.mem)
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) t.mem)
    (apart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i)) :
    ImageLoaded s.rip t.mem := by
  change memoryImage s.rip t.mem = Image.x86_64
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  rw [find_final_read s t _ frame (apart i (by simpa using inside))]


theorem entry_to_miss {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem)
    (pushApart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ Discv5.Bucket.X86_64.spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (code : LoopCode s.rip stop)
    (targetCanonical : canonical (findTarget s.rip) = true)
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop)
    (codeApart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i))
    (ctx : ∀ i < 8, FindUntouched s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i))
    (id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i))
    (slots : ∀ j < 256, ∀ i < 72, FindUntouched s
      (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i))
    (miss : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
      (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) = none) :
    ∃ u t events child, Replay s.rip stop s events t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧
      Cursor s.rip (29 : Site) t ∧
      t.regs.r14 = slotAddress (Discv5.SessionFind.X86_64.table s)
        (Discv5.SessionPut.chooseFreeOrOldest (Discv5.SessionFind.X86_64.slotData s) 256 0 0) ∧
      t.mem = u.mem ∧ LoopKept u t ∧ t.flags.df = s.flags.df := by
  obtain ⟨u, before, child, run, completed, pc, result, abi, grants, frame⟩ :=
    invoke_find live loaded pushApart code.away targetCanonical entry stopOutside
  have resultOrig := find_result_original s (fun i hi => (ctx i hi).1) id ep
    (fun j hj i hi => (slots j hj i hi).1)
  have zero : u.regs.rax = 0#64 := by
    rw [result, resultOrig]
    simp [Discv5.SessionFind.X86_64.resultAddress, miss]
  have at13 : Cursor s.rip (13 : Site) u :=
    ⟨pc, by simpa [entry.running] using abi.2.2.2.2.2.2.2.2.1,
      find_final_parent_image s u loaded frame codeApart⟩
  have r15 : u.regs.r15 = s.regs.rdi := by
    exact abi.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.1
  have table : u.mem.readSize .q (u.regs.r15 + 8#64) + 0x30db0#64 =
      Discv5.SessionFind.X86_64.table s := by
    rw [r15]
    unfold Discv5.SessionFind.X86_64.table Discv5.SessionFind.X86_64.context
    have word := find_final_word s u (Discv5.SessionFind.X86_64.context s) frame ctx
    simpa [Discv5.SessionFind.X86_64.context, Discv5.SessionFind.sessionsOffset] using congrArg (fun x : Address => x + 0x30db0#64) word
  have mapped : ∀ j < 256, (Discv5.SessionFind.X86_64.slotData s j).marker =
      u.mem.readSize .q (slotAddress (u.mem.readSize .q (u.regs.r15 + 8#64) + 0x30db0#64) j + 64#64) := by
    intro j hj
    rw [table]
    change s.mem.readSize .q (slotAddress (Discv5.SessionFind.X86_64.table s) j + 64#64) = _
    symm
    apply find_final_word s u _ frame
    intro i hi
    have a := slots j hj (64 + i) (by omega)
    simpa [slotAddress, BitVec.ofNat_add, BitVec.add_assoc] using a
  obtain ⟨t, later, laterRun, finalPC, chosen, finalMem, finalLive, kept, direction⟩ :=
    select_miss code at13 zero (Discv5.SessionFind.X86_64.slotData s) mapped
  have df : t.flags.df = s.flags.df := direction.trans (abi.2.2.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.2.2.2.2.2)
  refine ⟨u, t, before ++ later, child, run.append laterRun, completed, frame, abi,
    ⟨finalPC, finalLive, by simpa [finalMem] using at13.loaded⟩, ?_, finalMem, kept, df⟩
  simpa [table] using chosen


theorem entry_to_hit {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem)
    (pushApart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ Discv5.Bucket.X86_64.spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (code : LoopCode s.rip stop)
    (targetCanonical : canonical (findTarget s.rip) = true)
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop)
    (codeApart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i))
    (ctx : ∀ i < 8, SpillApart s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i))
    (id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i))
    (slots : ∀ j < 256, ∀ i < 72, SpillApart s
      (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i))
    (index : Nat)
    (hit : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
      (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) = some index)
    (nonzero : slotAddress (Discv5.SessionFind.X86_64.table s) index ≠ 0#64) :
    ∃ u t events child, Replay s.rip stop s events t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧
      Cursor s.rip (29 : Site) t ∧
      t.regs.r14 = slotAddress (Discv5.SessionFind.X86_64.table s) index ∧
      t.mem = u.mem ∧ LoopKept u t ∧ t.flags.df = s.flags.df := by
  obtain ⟨u, before, child, run, completed, pc, result, abi, grants, frame⟩ :=
    invoke_find live loaded pushApart code.away targetCanonical entry stopOutside
  have resultOrig := find_result_original s ctx id ep slots
  have value : u.regs.rax = slotAddress (Discv5.SessionFind.X86_64.table s) index := by
    rw [result, resultOrig]
    simp [Discv5.SessionFind.X86_64.resultAddress, hit, slotAddress]
  have at13 : Cursor s.rip (13 : Site) u :=
    ⟨pc, by simpa [entry.running] using abi.2.2.2.2.2.2.2.2.1,
      find_final_parent_image s u loaded frame codeApart⟩
  obtain ⟨t, later, laterRun, finalPC, chosen, finalMem, finalLive, kept, direction⟩ :=
    select_hit code at13 (by simpa [value] using nonzero)
  have df : t.flags.df = s.flags.df := direction.trans (abi.2.2.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.2.2.2.2.2)
  exact ⟨u, t, before ++ later, child, run.append laterRun, completed, frame, abi,
    ⟨finalPC, finalLive, by simpa [finalMem] using at13.loaded⟩, chosen.trans value, finalMem, kept, df⟩

end Discv5.SessionPut.X86_64
