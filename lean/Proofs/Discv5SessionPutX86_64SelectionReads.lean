import Proofs.Discv5SessionPutX86_64SelectionWriteTrace
import Proofs.Discv5SessionPutX86_64FindReads
import Proofs.Discv5SessionPutX86_64SelectReads
import Proofs.Discv5SessionPutX86_64FindPublic
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem entry_to_miss_wr {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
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
      t.mem = u.mem ∧ LoopKept u t ∧ t.flags.df = s.flags.df ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  obtain ⟨u, before, child, run, completed, pc, result, abi, grants, frame, firstBound, firstRead⟩ :=
    invoke_find_wr_bound live loaded lower pushApart code.away targetCanonical entry stopOutside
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
  have view := find_input_public_view s (fun i hi => (ctx i hi).1) id ep
    (fun j hj i hi => (slots j hj i hi).1)
  have contextRead : ∀ j < 8, ReadRegion s (u.regs.r15 + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    apply Or.inl; apply Or.inl
    have h := Discv5.Bucket.X86_64.offset_in (Discv5.SessionFind.X86_64.context_valid entry) hj
    simpa [Discv5.SessionFind.X86_64.context, r15, view.1] using h
  have markerRead : ∀ k < 256, ∀ j < 8, ReadRegion s
      (slotAddress (u.mem.readSize .q (u.regs.r15 + 8#64) + 0x30db0#64) k + 64#64 + BitVec.ofNat 64 j) := by
    intro k hk j hj
    apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inl
    have h := Discv5.SessionFind.X86_64.table_span entry (index := k) (off := 64) (width := 8) hk (by decide) j hj
    simpa [table, view.2.2.2.1, slotAddress] using h
  obtain ⟨t, later, laterRun, finalPC, chosen, finalMem, finalLive, kept, direction, noWrites, reads⟩ :=
    select_miss_wr contextRead markerRead code at13 zero (Discv5.SessionFind.X86_64.slotData s) mapped
  have df : t.flags.df = s.flags.df := direction.trans (abi.2.2.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.2.2.2.2.2)
  refine ⟨u, t, before ++ later, child, run.append laterRun, completed, frame, abi,
    ⟨finalPC, finalLive, by simpa [finalMem] using at13.loaded⟩, ?_, finalMem, kept, df, ?_⟩
  · simpa [table] using chosen
  · constructor
    · intro e member
      rcases List.mem_append.mp member with first | last
      · exact firstBound e first
      · intro p n write
        rw [noWrites e last] at write
        cases write
    · intro e member
      rcases List.mem_append.mp member with first | last
      · exact firstRead e first
      · exact reads e last


theorem entry_to_hit_wr {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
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
      t.mem = u.mem ∧ LoopKept u t ∧ t.flags.df = s.flags.df ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  obtain ⟨u, before, child, run, completed, pc, result, abi, grants, frame, firstBound, firstRead⟩ :=
    invoke_find_wr_bound live loaded lower pushApart code.away targetCanonical entry stopOutside
  have resultOrig := find_result_original s ctx id ep slots
  have value : u.regs.rax = slotAddress (Discv5.SessionFind.X86_64.table s) index := by
    rw [result, resultOrig]
    simp [Discv5.SessionFind.X86_64.resultAddress, hit, slotAddress]
  have at13 : Cursor s.rip (13 : Site) u :=
    ⟨pc, by simpa [entry.running] using abi.2.2.2.2.2.2.2.2.1,
      find_final_parent_image s u loaded frame codeApart⟩
  obtain ⟨t, later, laterRun, finalPC, chosen, finalMem, finalLive, kept, direction, noWrites, reads⟩ :=
    select_hit_wr code at13 (by simpa [value] using nonzero)
  have df : t.flags.df = s.flags.df := direction.trans (abi.2.2.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.2.2.2.2.2)
  refine ⟨u, t, before ++ later, child, run.append laterRun, completed, frame, abi,
    ⟨finalPC, finalLive, by simpa [finalMem] using at13.loaded⟩, chosen.trans value, finalMem, kept, df, ?_⟩
  constructor
  · intro e member
    rcases List.mem_append.mp member with first | last
    · exact firstBound e first
    · intro p n write
      rw [noWrites e last] at write
      cases write
  · intro e member
    rcases List.mem_append.mp member with first | last
    · exact firstRead e first
    · exact reads e last

end Discv5.SessionPut.X86_64
