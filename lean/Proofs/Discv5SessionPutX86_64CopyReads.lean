import Proofs.Discv5SessionPutX86_64CopyWriteTrace
import Proofs.Discv5SessionPutX86_64SelectionReads
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem first_copy_prepare_wr {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s) :
    ∃ events, Replay base stop s events (firstCopyReady base s) ∧
      Cursor base (32 : Site) (firstCopyReady base s) ∧
      (firstCopyReady base s).regs.rdi = s.regs.r14 ∧
      (firstCopyReady base s).regs.rsi = s.regs.rbx ∧
      (firstCopyReady base s).regs.rdx = 32#64 ∧
      (firstCopyReady base s).mem = s.mem ∧ LoopKept s (firstCopyReady base s) ∧ (∀ e ∈ events, e.write = none ∧ e.read = none) := by
  let a : Cpu := {s with regs := s.regs.set .rdi s.regs.r14, rip := sitePC base (30 : Site)}
  let b : Cpu := {a with regs := a.regs.set .rsi a.regs.rbx, rip := sitePC base (31 : Site)}
  let c : Cpu := {b with regs := b.regs.set .rdx 32#64, rip := sitePC base (32 : Site)}
  have first := move_at (j := 30) cursor (by rw [cursor.here]; exact code.away 29)
    .rdi .r14 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 30 a at first
  have second := move_at (j := 31) first.2 (by rw [first.2.here]; exact code.away 30)
    .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop a _ b ∧ Cursor base 31 b at second
  have effect : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ b = c := by
    rw [step_mov_reg_imm .d .rdx 32 second.2.live, second.2.here]
    simp [c, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, sitePC, offsets, BitVec.add_assoc]
    constructor <;> decide +kernel
  have op : instructionAt (31 : Site) = ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by decide +kernel
  have fetched := fetch_site base b 31 second.2.loaded second.2.here
  rw [op] at fetched
  have last : Replay base stop b [observe b ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩] c := by
    rw [← effect]
    exact .next second.2.live (by rw [second.2.here]; exact code.away 31) fetched (.done _)
  have at32 : Cursor base (32 : Site) c :=
    ⟨rfl, by simpa [c] using second.2.live, by simpa [c] using second.2.loaded⟩
  refine ⟨_, (first.1.append second.1).append last, ?_⟩
  change Cursor base 32 c ∧ _
  refine ⟨at32, ?_⟩
  simp [firstCopyReady, a, b, c, Regs.set, LoopKept, observe]


theorem second_copy_prepare_wr {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (33 : Site) s) :
    ∃ events, Replay base stop s events (secondCopyReady base s) ∧
      Cursor base (36 : Site) (secondCopyReady base s) ∧
      (secondCopyReady base s).regs.rdi = s.regs.r14 + 32#64 ∧
      (secondCopyReady base s).regs.rsi = s.regs.rbp ∧
      (secondCopyReady base s).regs.rdx = 32#64 ∧
      (secondCopyReady base s).mem = s.mem ∧ LoopKept s (secondCopyReady base s) ∧ (∀ e ∈ events, e.write = none ∧ e.read = none) := by
  let a : Cpu := {s with regs := s.regs.set .rdi (s.regs.r14 + 32#64), rip := sitePC base (34 : Site)}
  let b : Cpu := {a with regs := a.regs.set .rsi a.regs.rbp, rip := sitePC base (35 : Site)}
  let c : Cpu := {b with regs := b.regs.set .rdx 32#64, rip := sitePC base (36 : Site)}
  have effect : step ⟨.lea .q .rdi (relative .r14 32), 4⟩ s = a := by
    rw [step_lea .q .rdi _ cursor.live rfl, cursor.here]
    simp [a, relative, Ea.offset, Regs.get, Value.writeView_q, sitePC, offsets, BitVec.add_assoc]
    rfl
  have op : instructionAt (33 : Site) = ⟨.lea .q .rdi (relative .r14 32), 4⟩ := by decide +kernel
  have fetched := fetch_site base s 33 cursor.loaded cursor.here
  rw [op] at fetched
  have first : Replay base stop s [observe s ⟨.lea .q .rdi (relative .r14 32), 4⟩] a := by
    rw [← effect]
    exact .next cursor.live (by rw [cursor.here]; exact code.away 33) fetched (.done _)
  have at34 : Cursor base (34 : Site) a :=
    ⟨rfl, by simpa [a] using cursor.live, by simpa [a] using cursor.loaded⟩
  have second := move_at (j := 35) at34 (by rw [at34.here]; exact code.away 34)
    .rsi .rbp 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop a _ b ∧ Cursor base 35 b at second
  have effect' : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ b = c := by
    rw [step_mov_reg_imm .d .rdx 32 second.2.live, second.2.here]
    simp [c, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, sitePC, offsets, BitVec.add_assoc]
    constructor <;> decide +kernel
  have op' : instructionAt (35 : Site) = ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by decide +kernel
  have fetched' := fetch_site base b 35 second.2.loaded second.2.here
  rw [op'] at fetched'
  have last : Replay base stop b [observe b ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩] c := by
    rw [← effect']
    exact .next second.2.live (by rw [second.2.here]; exact code.away 35) fetched' (.done _)
  have at36 : Cursor base (36 : Site) c :=
    ⟨rfl, by simpa [c] using second.2.live, by simpa [c] using second.2.loaded⟩
  refine ⟨_, (first.append second.1).append last, ?_⟩
  change Cursor base 36 c ∧ _
  refine ⟨at36, ?_⟩
  simp [secondCopyReady, a, b, c, Regs.set, LoopKept, observe]

theorem first_copy_invoke_wr {base stop : Address} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants} {orig : Cpu}
    (lower : 128 ≤ orig.regs.rsp.toNat)
    (stack : s.regs.rsp - 8#64 = (findInput orig).regs.rsp)
    (subset : ∀ q, (Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q → (outputSlot orig).Contains q)
    (sourceRead : ∀ q, (Discv5.Copy.X86_64.source (firstCopyInput base s)).Contains q → ReadRegion orig q)
    (stackRead : ∀ q, (Discv5.Copy.X86_64.stack (firstCopyInput base s)).Contains q → ReadRegion orig q)
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (entry : Discv5.Copy.X86_64.Entry grants (firstCopyInput base s))
    (outside : ¬(Discv5.Copy.X86_64.code (firstCopyInput base s)).Contains stop) :
    ∃ t events child,
      Replay base stop s events t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput base s) t child ∧
      t.rip = sitePC base (33 : Site) ∧
      Discv5.Copy.X86_64.readBytes t.mem (firstCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput base s).mem
          (firstCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept (firstCopyInput base s) ∧
      t.regs.rsp = s.regs.rsp ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
        t.mem.read a = (firstCopyInput base s).mem.read a) ∧
      (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨before, prepared, at32, _, _, _, _, _, noWrites⟩ := first_copy_prepare_wr code cursor
  have call := first_copy_call_entry at32.loaded at32.live at32.here
    (by rw [at32.here]; exact code.away 32) targetCanonical
  have nextPc : (firstCopyReady base s).rip + 5#64 = sitePC base (33 : Site) := by
    rw [at32.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have actual : step ⟨.call (.rel (-7066)), 5⟩ (firstCopyReady base s) = firstCopyInput base s := by
    have target : (firstCopyReady base s).rip + 5#64 + (-7066#64) = copyTarget base := by
      rw [at32.here]; simpa only [sitePC, offsets] using first_copy_call_target base
    have can : canonical ((firstCopyReady base s).rip + 5#64 + (-7066#64)) = true := by
      rw [target]; exact targetCanonical
    change step ⟨.call (.rel (-7066#64)), 5⟩ _ = _
    rw [step_call_rel (-7066#64) at32.live (len := 5) can, target, nextPc]
    rfl
  dsimp only at call
  rw [actual] at call
  obtain ⟨t, child, childRun, completed, copied, result, kept, sp, pc, safety, frame⟩ :=
    copy_checked_call_at_stop entry rfl outside
  refine ⟨t, (before ++ _) ++ child.map copyObservation, child,
    (prepared.append call.1).append childRun, completed, ?_, ?_, kept, ?_, frame, ?_⟩
  · exact pc.trans (first_copy_input_resume base s)
  · simpa [firstCopyInput, firstCopyReady, Regs.set] using copied
  · simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using sp

  · constructor
    · intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with (setup | rfl) | inner
      · intro p n write
        rw [(noWrites e setup).1] at write
        cases write
      · have readyStack : (firstCopyReady base s).regs.rsp - 8#64 = (findInput orig).regs.rsp := by
          simpa [firstCopyReady, Regs.set] using stack
        rw [readyStack]
        exact call_slot_bound orig lower _ _
      · exact copy_child_writes entry completed subset e inner
    · intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with (setup | rfl) | inner
      · intro p n read j hj
        rw [(noWrites e setup).2] at read
        cases read
      · intro p n read j hj
        cases read
      · exact copy_child_reads entry completed sourceRead stackRead e inner


theorem second_copy_invoke_wr {base stop : Address} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants} {orig : Cpu}
    (lower : 128 ≤ orig.regs.rsp.toNat)
    (stack : s.regs.rsp - 8#64 = (findInput orig).regs.rsp)
    (subset : ∀ q, (Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains q → (outputSlot orig).Contains q)
    (sourceRead : ∀ q, (Discv5.Copy.X86_64.source (secondCopyInput base s)).Contains q → ReadRegion orig q)
    (stackRead : ∀ q, (Discv5.Copy.X86_64.stack (secondCopyInput base s)).Contains q → ReadRegion orig q)
    (code : LoopCode base stop) (cursor : Cursor base (33 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (entry : Discv5.Copy.X86_64.Entry grants (secondCopyInput base s))
    (outside : ¬(Discv5.Copy.X86_64.code (secondCopyInput base s)).Contains stop) :
    ∃ t events child,
      Replay base stop s events t ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput base s) t child ∧
      t.rip = sitePC base (37 : Site) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput base s).mem
          (secondCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept (secondCopyInput base s) ∧
      t.regs.rsp = s.regs.rsp ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains a →
        t.mem.read a = (secondCopyInput base s).mem.read a) ∧
      (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨before, prepared, at32, _, _, _, _, _, noWrites⟩ := second_copy_prepare_wr code cursor
  have call := second_copy_call_entry at32.loaded at32.live at32.here
    (by rw [at32.here]; exact code.away 36) targetCanonical
  have nextPc : (secondCopyReady base s).rip + 5#64 = sitePC base (37 : Site) := by
    rw [at32.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have actual : step ⟨.call (.rel (-7083)), 5⟩ (secondCopyReady base s) = secondCopyInput base s := by
    have target : (secondCopyReady base s).rip + 5#64 + (-7083#64) = copyTarget base := by
      rw [at32.here]; simpa only [sitePC, offsets] using second_copy_call_target base
    have can : canonical ((secondCopyReady base s).rip + 5#64 + (-7083#64)) = true := by
      rw [target]; exact targetCanonical
    change step ⟨.call (.rel (-7083#64)), 5⟩ _ = _
    rw [step_call_rel (-7083#64) at32.live (len := 5) can, target, nextPc]
    rfl
  dsimp only at call
  rw [actual] at call
  obtain ⟨t, child, childRun, completed, copied, result, kept, sp, pc, safety, frame⟩ :=
    copy_checked_call_at_stop entry rfl outside
  refine ⟨t, (before ++ _) ++ child.map copyObservation, child,
    (prepared.append call.1).append childRun, completed, ?_, ?_, kept, ?_, frame, ?_⟩
  · exact pc.trans (second_copy_input_resume base s)
  · simpa [secondCopyInput, secondCopyReady, Regs.set] using copied
  · simpa [secondCopyInput, secondCopyReady, Regs.set, BitVec.sub_add_cancel] using sp



  · constructor
    · intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with (setup | rfl) | inner
      · intro p n write
        rw [(noWrites e setup).1] at write
        cases write
      · have readyStack : (secondCopyReady base s).regs.rsp - 8#64 = (findInput orig).regs.rsp := by
          simpa [secondCopyReady, Regs.set] using stack
        rw [readyStack]
        exact call_slot_bound orig lower _ _
      · exact copy_child_writes entry completed subset e inner
    · intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with (setup | rfl) | inner
      · intro p n read j hj
        rw [(noWrites e setup).2] at read
        cases read
      · intro p n read j hj
        cases read
      · exact copy_child_reads entry completed sourceRead stackRead e inner



theorem both_copies_wr {base stop : Address} {s : Cpu}
    {firstGrants secondGrants : Discv5.Copy.X86_64.Grants} {orig : Cpu}
    (lower : 128 ≤ orig.regs.rsp.toNat)
    (stack : s.regs.rsp - 8#64 = (findInput orig).regs.rsp)
    (firstSubset : ∀ q, (Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q → (outputSlot orig).Contains q)
    (secondSubset : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ∀ q, (Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains q → (outputSlot orig).Contains q)
    (firstSource : ∀ q, (Discv5.Copy.X86_64.source (firstCopyInput base s)).Contains q → ReadRegion orig q)
    (firstStack : ∀ q, (Discv5.Copy.X86_64.stack (firstCopyInput base s)).Contains q → ReadRegion orig q)
    (secondSource : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ∀ q, (Discv5.Copy.X86_64.source (secondCopyInput base u)).Contains q → ReadRegion orig q)
    (secondStack : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ∀ q, (Discv5.Copy.X86_64.stack (secondCopyInput base u)).Contains q → ReadRegion orig q)
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (firstEntry : Discv5.Copy.X86_64.Entry firstGrants (firstCopyInput base s))
    (firstOutside : ¬(Discv5.Copy.X86_64.code (firstCopyInput base s)).Contains stop)
    (codeOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (callApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j)
    (secondCodeOutside : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains (base + BitVec.ofNat 64 i))
    (secondEntry : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      Discv5.Copy.X86_64.Entry secondGrants (secondCopyInput base u))
    (secondOutside : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ¬(Discv5.Copy.X86_64.code (secondCopyInput base u)).Contains stop) :
    ∃ u t events firstTrace secondTrace, Replay base stop s events t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput base s) u firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput base u) t secondTrace ∧
      t.rip = sitePC base (37 : Site) ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r15 = s.regs.r15 ∧ t.ms = none ∧ Cursor base (37 : Site) t ∧
      Discv5.Copy.X86_64.readBytes u.mem (firstCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput base s).mem
          (firstCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput base u).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput base u).mem
          (secondCopyInput base u).regs.rsi 32) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
        u.mem.read a = (firstCopyInput base s).mem.read a) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains a →
        t.mem.read a = (secondCopyInput base u).mem.read a) ∧
      (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨u, before, firstTrace, firstRun, firstDone, pcU, copied1, kept1, spU, frame1, bound1, read1⟩ :=
    first_copy_invoke_wr lower stack firstSubset firstSource firstStack code cursor targetCanonical firstEntry firstOutside
  have saved1 := first_copy_final_kept base s u kept1
  have at33 : Cursor base (33 : Site) u :=
    ⟨pcU, by simpa [cursor.live] using saved1.2.2.2.2.2.2,
      first_copy_final_image base s u cursor.loaded frame1 codeOutside callApart⟩
  obtain ⟨t, later, secondTrace, secondRun, secondDone, pcT, copied2, kept2, spT, frame2, bound2, read2⟩ :=
    second_copy_invoke_wr lower (by simpa [spU] using stack) (secondSubset u firstTrace firstDone) (secondSource u firstTrace firstDone) (secondStack u firstTrace firstDone) code at33 targetCanonical (secondEntry u firstTrace firstDone)
      (secondOutside u firstTrace firstDone)
  have h14 := congrArg (fun x : Cpu => x.regs.r14) kept2
  have h12 := congrArg (fun x : Cpu => x.regs.r12) kept2
  have h13 := congrArg (fun x : Cpu => x.regs.r13) kept2
  have h15 := congrArg (fun x : Cpu => x.regs.r15) kept2
  have hm := congrArg (fun x : Cpu => x.ms) kept2
  have saved2 : t.regs.r14 = u.regs.r14 ∧ t.regs.r12 = u.regs.r12 ∧
      t.regs.r13 = u.regs.r13 ∧ t.regs.r15 = u.regs.r15 ∧ t.ms = u.ms := by
    simpa [Discv5.Copy.X86_64.kept, secondCopyInput, secondCopyReady, Regs.set] using
      And.intro h14 (And.intro h12 (And.intro h13 (And.intro h15 hm)))
  have liveT : t.ms = none := saved2.2.2.2.2.trans at33.live
  have imageT : ImageLoaded base t.mem :=
    second_copy_final_image base u t at33.loaded frame2 (secondCodeOutside u firstTrace firstDone)
      (by simpa [spU] using callApart)
  refine ⟨u, t, before ++ later, firstTrace, secondTrace, firstRun.append secondRun,
    firstDone, secondDone, pcT, spT.trans spU, saved2.1.trans saved1.1,
    saved2.2.1.trans saved1.2.2.2.1, saved2.2.2.1.trans saved1.2.2.2.2.1,
    saved2.2.2.2.1.trans saved1.2.2.2.2.2.1, liveT,
    ⟨pcT, liveT, imageT⟩, copied1, copied2, frame1, frame2, ?_⟩
  constructor
  · intro e member
    rcases List.mem_append.mp member with first | second
    · exact bound1 e first
    · exact bound2 e second
  · intro e member
    rcases List.mem_append.mp member with first | second
    · exact read1 e first
    · exact read2 e second



theorem both_copies_from_original_wr {base stop : Address} {s : Cpu}
    {firstGrants secondGrants : Discv5.Copy.X86_64.Grants} {orig : Cpu}
    (lower : 128 ≤ orig.regs.rsp.toNat)
    (stack : s.regs.rsp - 8#64 = (findInput orig).regs.rsp)
    (firstSubset : ∀ q, (Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q → (outputSlot orig).Contains q)
    (secondSubset : ∀ q, (Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains q → (outputSlot orig).Contains q)
    (firstSource : ∀ q, (Discv5.Copy.X86_64.source (firstCopyInput base s)).Contains q → ReadRegion orig q)
    (firstStack : ∀ q, (Discv5.Copy.X86_64.stack (firstCopyInput base s)).Contains q → ReadRegion orig q)
    (secondSource : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ∀ q, (Discv5.Copy.X86_64.source (secondCopyInput base u)).Contains q → ReadRegion orig q)
    (secondStack : ∀ u child, Discv5.Copy.X86_64.Completed (firstCopyInput base s) u child →
      ∀ q, (Discv5.Copy.X86_64.stack (secondCopyInput base u)).Contains q → ReadRegion orig q)
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (firstEntry : Discv5.Copy.X86_64.Entry firstGrants (firstCopyInput base s))
    (secondEntry : Discv5.Copy.X86_64.Entry secondGrants (secondCopyInput base s))
    (outside : ¬(Discv5.Copy.X86_64.code (firstCopyInput base s)).Contains stop)
    (parentFirstOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (parentSecondOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (parentCallApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j)
    (copyFirstOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains
        (copyTarget base + BitVec.ofNat 64 i))
    (copyCallApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    ∃ u t events firstTrace secondTrace, Replay base stop s events t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput base s) u firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput base u) t secondTrace ∧
      Cursor base (37 : Site) t ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r15 = s.regs.r15 ∧
      Discv5.Copy.X86_64.readBytes u.mem (firstCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput base s).mem
          (firstCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput base u).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput base u).mem
          (secondCopyInput base u).regs.rsi 32) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
        u.mem.read a = (firstCopyInput base s).mem.read a) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains a →
        t.mem.read a = (secondCopyInput base u).mem.read a) ∧
      (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  have firstFacts (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      Discv5.Copy.X86_64.kept u = Discv5.Copy.X86_64.kept (firstCopyInput base s) ∧
      u.regs.rsp = s.regs.rsp ∧ u.ms = none ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q →
        u.mem.read q = (firstCopyInput base s).mem.read q) := by
    have abi := X86_64.discv5_copy.equal.abi firstGrants _ u tr firstEntry done
    have safe := X86_64.discv5_copy.equal.memorySafety firstGrants _ u tr firstEntry done
    have stable := first_copy_final_kept base s u abi.1
    refine ⟨abi.1, ?_, ?_, safe.2⟩
    · simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using abi.2.1
    · simpa [cursor.live] using stable.2.2.2.2.2.2
  have secondActual (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      Discv5.Copy.X86_64.Entry secondGrants (secondCopyInput base u) := by
    obtain ⟨keep, sp, live, frame⟩ := firstFacts u tr done
    exact second_entry_from_original secondEntry keep sp live frame copyFirstOutside copyCallApart
  have dstEqual (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      Discv5.Copy.X86_64.destination (secondCopyInput base u) =
        Discv5.Copy.X86_64.destination (secondCopyInput base s) := by
    have keep := (firstFacts u tr done).1
    have reg := (first_copy_final_kept base s u keep).1
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, Regs.set, reg]
  have secondCode (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      ∀ i < Image.x86_64.length, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains
        (base + BitVec.ofNat 64 i) := by
    simpa [dstEqual u tr done] using parentSecondOutside
  have secondStop (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      ¬(Discv5.Copy.X86_64.code (secondCopyInput base u)).Contains stop := by
    simpa [Discv5.Copy.X86_64.code, firstCopyInput, secondCopyInput] using outside
  obtain ⟨u, t, events, firstTrace, secondTrace, run, done1, done2, pc, sp, r14, r12, r13, r15,
      live, ct, copied1, copied2, frame1, frame2, bound, reads⟩ :=
    both_copies_wr lower stack firstSubset (by
      intro u child done q inside
      exact secondSubset q ((dstEqual u child done) ▸ inside)) firstSource firstStack secondSource secondStack code cursor targetCanonical firstEntry outside parentFirstOutside parentCallApart
      secondCode secondActual secondStop
  exact ⟨u, t, events, firstTrace, secondTrace, run, done1, done2, ct, sp, r14, r12, r13, r15, copied1, copied2, frame1, frame2, bound, reads⟩



theorem selection_to_copies_wr {stop : Address} {s u selectedState : Cpu}
    {selected : Address} {firstGrants secondGrants : Discv5.Copy.X86_64.Grants}
    (lower : 128 ≤ s.regs.rsp.toNat)
    (firstSubset : ∀ q, (Discv5.Copy.X86_64.destination (firstCopyInput s.rip selectedState)).Contains q →
      (Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q)
    (secondSubset : ∀ q, (Discv5.Copy.X86_64.destination (secondCopyInput s.rip selectedState)).Contains q →
      (Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q)
    (firstSource : ∀ q, (Discv5.Copy.X86_64.source (firstCopyInput s.rip selectedState)).Contains q → ReadRegion s q)
    (firstStack : ∀ q, (Discv5.Copy.X86_64.stack (firstCopyInput s.rip selectedState)).Contains q → ReadRegion s q)
    (secondSource : ∀ a child, Discv5.Copy.X86_64.Completed (firstCopyInput s.rip selectedState) a child →
      ∀ q, (Discv5.Copy.X86_64.source (secondCopyInput s.rip a)).Contains q → ReadRegion s q)
    (secondStack : ∀ a child, Discv5.Copy.X86_64.Completed (firstCopyInput s.rip selectedState) a child →
      ∀ q, (Discv5.Copy.X86_64.stack (secondCopyInput s.rip a)).Contains q → ReadRegion s q)
    (code : LoopCode s.rip stop) (cursor : Cursor s.rip (29 : Site) selectedState)
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) u.mem)
    (abi : Discv5.SessionFind.X86_64.ABI (findInput s) u)
    (memory : selectedState.mem = u.mem) (kept : LoopKept u selectedState)
    (chosen : selectedState.regs.r14 = selected)
    (direction : selectedState.flags.df = (findInput s).flags.df)
    (copyCanonical : canonical (copyTarget s.rip) = true)
    (firstEntry : Discv5.Copy.X86_64.Entry firstGrants
      (firstCopyInput s.rip (selectionProxy s.rip s selected)))
    (secondEntry : Discv5.Copy.X86_64.Entry secondGrants
      (secondCopyInput s.rip (selectionProxy s.rip s selected)))
    (outside : ¬(Discv5.Copy.X86_64.code
      (firstCopyInput s.rip (selectionProxy s.rip s selected))).Contains stop)
    (parentFirstOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip (selectionProxy s.rip s selected))).Contains
        (s.rip + BitVec.ofNat 64 i))
    (parentSecondOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip (selectionProxy s.rip s selected))).Contains
        (s.rip + BitVec.ofNat 64 i))
    (parentCallApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j)
    (copyFirstOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip (selectionProxy s.rip s selected))).Contains
        (copyTarget s.rip + BitVec.ofNat 64 i))
    (copyStackOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (copyTarget s.rip + BitVec.ofNat 64 i))
    (copyCallApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) :
    ∃ a t events firstTrace secondTrace, Replay s.rip stop selectedState events t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip selectedState) a firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) t secondTrace ∧
      Cursor s.rip (37 : Site) t ∧ a.regs.rsp = selectedState.regs.rsp ∧ a.regs.r14 = selected ∧ a.regs.rbp = selectedState.regs.rbp ∧ t.regs.rsp = selectedState.regs.rsp ∧
      t.regs.r14 = selected ∧ t.regs.r12 = selectedState.regs.r12 ∧
      t.regs.r13 = selectedState.regs.r13 ∧ t.regs.r15 = selectedState.regs.r15 ∧
      Discv5.Copy.X86_64.readBytes a.mem (firstCopyInput s.rip selectedState).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput s.rip selectedState).mem
          (firstCopyInput s.rip selectedState).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput s.rip a).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput s.rip a).mem
          (secondCopyInput s.rip a).regs.rsi 32) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip selectedState)).Contains q →
        a.mem.read q = (firstCopyInput s.rip selectedState).mem.read q) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (secondCopyInput s.rip a).mem.read q) ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  let p := selectionProxy s.rip s selected
  have rsp : selectedState.regs.rsp = p.regs.rsp := by
    simpa [p, selectionProxy, Regs.set] using kept.2.2.2.2.2.trans abi.2.1
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip selectedState) =
      Discv5.Copy.X86_64.destination (firstCopyInput s.rip p) := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, p, selectionProxy, Regs.set, chosen]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip selectedState) =
      Discv5.Copy.X86_64.destination (secondCopyInput s.rip p) := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, p, selectionProxy, Regs.set, chosen]
  have entry1 := first_entry_from_original firstEntry frame abi memory kept chosen direction cursor.live copyStackOutside copyCallApart
  have entry2 := second_entry_from_selection_original secondEntry frame abi memory kept chosen direction cursor.live copyStackOutside copyCallApart
  have stack : selectedState.regs.rsp - 8#64 = (findInput s).regs.rsp := by
    rw [rsp]; simp [p, selectionProxy, Regs.set, BitVec.add_sub_cancel]
  obtain ⟨a, t, events, firstTrace, secondTrace, run, done1, done2, ct, sp, r14, r12, r13, r15,
      copied1, copied2, frame1, frame2, bound, reads⟩ :=
    both_copies_from_original_wr lower stack firstSubset secondSubset firstSource firstStack secondSource secondStack code cursor copyCanonical entry1 entry2
      (by simpa [Discv5.Copy.X86_64.code, firstCopyInput] using outside)
      (by simpa [dest1] using parentFirstOutside)
      (by simpa [dest2] using parentSecondOutside)
      (by simpa [stack] using parentCallApart)
      (by simpa [dest1] using copyFirstOutside)
      (by simpa [stack] using copyCallApart)
  have firstAbi := X86_64.discv5_copy.equal.abi firstGrants _ a firstTrace entry1 done1
  have spA : a.regs.rsp = selectedState.regs.rsp := by
    simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using firstAbi.2.1
  have firstKept := first_copy_final_kept s.rip selectedState a firstAbi.1
  have a14 : a.regs.r14 = selected := firstKept.1.trans chosen
  exact ⟨a, t, events, firstTrace, secondTrace, run, done1, done2, ct, spA, a14, firstKept.2.2.1, sp, r14.trans chosen,
    r12, r13, r15, copied1, copied2, frame1, frame2, bound, reads⟩



theorem selection_to_copies_from_entry_wr {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy authority g1 g2 stop s) (lower : 128 ≤ s.regs.rsp.toNat) :
    ∃ u v a t events child firstTrace secondTrace,
      Replay s.rip stop s events t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧ v.mem = u.mem ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) t secondTrace ∧
      Cursor s.rip (37 : Site) t ∧ t.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      t.regs.rsp = (findInput s).regs.rsp + 8#64 ∧
      t.regs.r12 = s.regs.rcx ∧ t.regs.r13 = s.regs.r8 ∧ t.regs.r15 = s.regs.rdi ∧
      v.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      a.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      v.regs.rbx = s.regs.rsi ∧ v.regs.rbp = s.regs.rdx ∧ a.regs.rbp = s.regs.rdx ∧
      v.regs.rsp = ((findInput s).regs.rsp + 8#64) ∧ a.regs.rsp = ((findInput s).regs.rsp + 8#64) ∧
      Discv5.Copy.X86_64.readBytes a.mem (firstCopyInput s.rip v).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput s.rip v).mem
          (firstCopyInput s.rip v).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput s.rip a).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput s.rip a).mem
          (secondCopyInput s.rip a).regs.rsi 32) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        a.mem.read q = (firstCopyInput s.rip v).mem.read q) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (secondCopyInput s.rip a).mem.read q) ∧
      (∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
        (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (findInput s).mem.read q) ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  let selected := Discv5.SessionPut.ExpectedX86_64.selectedAddress s
  have selection : ∃ u v events child, Replay s.rip stop s events v ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧ Cursor s.rip (29 : Site) v ∧
      v.regs.r14 = selected ∧ v.mem = u.mem ∧ LoopKept u v ∧ v.flags.df = s.flags.df ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
    cases hit : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
        (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) with
    | none =>
      obtain ⟨u, v, events, child, run, complete, frame, abi, cv, chosen, mem, kept, df, bound, reads⟩ :=
        entry_to_miss_wr p.live p.loaded lower p.pushApart p.code p.findCanonical p.findEntry p.findStop
          p.codeApart p.ctx p.id p.endpoint p.slots hit
      refine ⟨u, v, events, child, run, complete, frame, abi, cv, ?_, mem, kept, df, bound, reads⟩
      simpa [selected, Discv5.SessionPut.ExpectedX86_64.selectedAddress,
        Discv5.SessionPut.selected, Discv5.SessionFind.slotCount, hit] using chosen
    | some index =>
      have nonzero : slotAddress (Discv5.SessionFind.X86_64.table s) index ≠ 0#64 := by
        simpa [selected, Discv5.SessionPut.ExpectedX86_64.selectedAddress,
          Discv5.SessionPut.selected, hit] using (selected_address_bounds s p.tableNonzero p.tableValid).1
      obtain ⟨u, v, events, child, run, complete, frame, abi, cv, chosen, mem, kept, df, bound, reads⟩ :=
        entry_to_hit_wr p.live p.loaded lower p.pushApart p.code p.findCanonical p.findEntry p.findStop
          p.codeApart (fun i hi => (p.ctx i hi).1) p.id p.endpoint
          (fun j hj i hi => (p.slots j hj i hi).1) index hit nonzero
      refine ⟨u, v, events, child, run, complete, frame, abi, cv, ?_, mem, kept, df, bound, reads⟩
      simpa [selected, Discv5.SessionPut.ExpectedX86_64.selectedAddress,
        Discv5.SessionPut.selected, hit] using chosen
  obtain ⟨u, v, before, child, run, complete, frame, abi, cv, chosen, mem, kept, df, firstBound, firstRead⟩ := selection
  have df' : v.flags.df = (findInput s).flags.df :=
    df.trans (find_input_registers s).2.2.2.2.2.2.2.2.2.symm
  have regions := frame_regions_from_bounds s lower (selected_address_bounds s p.tableNonzero p.tableValid).2
  have subset1 : ∀ q, (Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q → (outputSlot s).Contains q := by
    intro q inside
    by_cases output : (outputSlot s).Contains q
    · exact output
    · apply False.elim
      apply regions.first q output
      simpa [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, Regs.set, chosen, selected, firstSlot] using inside
  have subset2 : ∀ q, (Discv5.Copy.X86_64.destination (secondCopyInput s.rip v)).Contains q → (outputSlot s).Contains q := by
    intro q inside
    by_cases output : (outputSlot s).Contains q
    · exact output
    · apply False.elim
      apply regions.second q output
      simpa [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, Regs.set, chosen, selected, secondSlot] using inside
  have saved := find_input_registers s
  have vbx : v.regs.rbx = s.regs.rsi := kept.1.trans (abi.2.2.1.trans saved.2.2.2.2.2.1)
  have vbp : v.regs.rbp = s.regs.rdx := kept.2.1.trans (abi.2.2.2.1.trans saved.2.2.2.2.2.2.1)
  have vsp : v.regs.rsp = (findInput s).regs.rsp + 8#64 := kept.2.2.2.2.2.trans abi.2.1
  have source1 : ∀ q, (Discv5.Copy.X86_64.source (firstCopyInput s.rip v)).Contains q → ReadRegion s q := by
    intro q h
    apply Or.inl; apply Or.inr; apply Or.inl
    simpa [Discv5.Copy.X86_64.source, Discv5.SessionFind.X86_64.needleLoan,
      Discv5.SessionFind.X86_64.needle, firstCopyInput, firstCopyReady, Regs.set, vbx, saved.2.2.1] using h
  have stack1 : ∀ q, (Discv5.Copy.X86_64.stack (firstCopyInput s.rip v)).Contains q → ReadRegion s q := by
    intro q h
    apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    simpa [Discv5.Copy.X86_64.stack, Discv5.SessionFind.X86_64.returnSlot,
      firstCopyInput, firstCopyReady, Regs.set, vsp, BitVec.add_sub_cancel] using h
  have actualEntry := first_entry_from_original p.firstEntry frame abi mem kept chosen df' cv.live p.copyStackOutside p.copyCallApart
  have source2 : ∀ a child, Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a child →
      ∀ q, (Discv5.Copy.X86_64.source (secondCopyInput s.rip a)).Contains q → ReadRegion s q := by
    intro a child done q h
    have childAbi := X86_64.discv5_copy.equal.abi _ _ a child actualEntry done
    have abp := (first_copy_final_kept s.rip v a childAbi.1).2.2.1.trans vbp
    apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    simpa [Discv5.Copy.X86_64.source, Discv5.SessionFind.X86_64.endpointLoan,
      Discv5.SessionFind.X86_64.endpoint, secondCopyInput, secondCopyReady, Regs.set, abp, saved.2.2.2.1] using h
  have stack2 : ∀ a child, Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a child →
      ∀ q, (Discv5.Copy.X86_64.stack (secondCopyInput s.rip a)).Contains q → ReadRegion s q := by
    intro a child done q h
    have childAbi := X86_64.discv5_copy.equal.abi _ _ a child actualEntry done
    have asp : a.regs.rsp = v.regs.rsp := by
      simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using childAbi.2.1
    apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    simpa [Discv5.Copy.X86_64.stack, Discv5.SessionFind.X86_64.returnSlot,
      secondCopyInput, secondCopyReady, Regs.set, asp, vsp, BitVec.add_sub_cancel] using h
  obtain ⟨a, t, later, firstTrace, secondTrace, laterRun, done1, done2, ct, spA, a14, abp, sp, r14, r12, r13, r15,
      copied1, copied2, frame1, frame2, laterBound, laterRead⟩ :=
    selection_to_copies_wr lower subset1 subset2 source1 stack1 source2 stack2 p.code cv frame abi mem kept chosen df' p.copyCanonical p.firstEntry p.secondEntry
      p.copyOutside p.parentFirstOutside p.parentSecondOutside p.parentCallApart
      p.copyFirstOutside p.copyStackOutside p.copyCallApart
  have stackV : v.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [vsp]; exact BitVec.add_sub_cancel _ _
  have stackA : a.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [spA]; exact stackV
  have allFrame : ∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
      (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
      t.mem.read q = (findInput s).mem.read q := by
    intro q stack away dest1 dest2
    rw [second_copy_final_read s.rip a t q frame2 dest2 (by simpa [stackA] using away)]
    rw [first_copy_final_read s.rip v a q frame1 dest1 (by simpa [stackV] using away)]
    rw [mem, frame q stack]
  refine ⟨u, v, a, t, before ++ later, child, firstTrace, secondTrace, run.append laterRun,
    complete, frame, mem, done1, done2, ct, r14, ?_, ?_, ?_, ?_, chosen, a14, vbx, vbp, abp.trans vbp, vsp, spA.trans vsp, copied1, copied2, frame1, frame2, allFrame, ?_⟩
  · exact sp.trans (kept.2.2.2.2.2.trans abi.2.1)
  · exact r12.trans (kept.2.2.1.trans (abi.2.2.2.2.1.trans saved.2.2.2.2.2.2.2.1))
  · exact r13.trans (kept.2.2.2.1.trans (abi.2.2.2.2.2.1.trans saved.2.2.2.2.2.2.2.2.1))
  · exact r15.trans (kept.2.2.2.2.1.trans (abi.2.2.2.2.2.2.2.1.trans saved.2.2.2.2.1))

  · constructor
    · intro e member
      rcases List.mem_append.mp member with before | after
      · exact firstBound e before
      · exact laterBound e after
    · intro e member
      rcases List.mem_append.mp member with before | after
      · exact firstRead e before
      · exact laterRead e after

end Discv5.SessionPut.X86_64
