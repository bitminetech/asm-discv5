import Proofs.Discv5SessionPutX86_64PublicScan
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option linter.unnecessarySimpa false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def firstCopySetupTrace (base : Address) : List Access :=
  [⟨sitePC base (29 : Site), 3, none, none⟩,
   ⟨sitePC base (30 : Site), 3, none, none⟩,
   ⟨sitePC base (31 : Site), 5, none, none⟩]

def secondCopySetupTrace (base : Address) : List Access :=
  [⟨sitePC base (33 : Site), 4, none, none⟩,
   ⟨sitePC base (34 : Site), 3, none, none⟩,
   ⟨sitePC base (35 : Site), 5, none, none⟩]

theorem first_copy_setup_public {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s) :
    Replay base stop s (firstCopySetupTrace base) (firstCopyReady base s) := by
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
  have run := (first.1.append second.1).append last
  change Replay base stop s _ (firstCopyReady base s) at run
  simpa [firstCopySetupTrace, observe, cursor.here, first.2.here, second.2.here] using run

theorem second_copy_setup_public {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (33 : Site) s) :
    Replay base stop s (secondCopySetupTrace base) (secondCopyReady base s) := by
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
  have run := (first.append second.1).append last
  change Replay base stop s _ (secondCopyReady base s) at run
  simpa [secondCopySetupTrace, observe, cursor.here, at34.here, second.2.here] using run

theorem first_copy_invoke_public {base stop : Address} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants}
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (entry : Discv5.Copy.X86_64.Entry grants (firstCopyInput base s))
    (outside : ¬(Discv5.Copy.X86_64.code (firstCopyInput base s)).Contains stop) :
    ∃ t child,
      Replay base stop s ((firstCopySetupTrace base ++ [⟨sitePC base (32 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ child.map copyObservation) t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput base s) t child ∧
      t.rip = sitePC base (33 : Site) ∧
      Discv5.Copy.X86_64.readBytes t.mem (firstCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput base s).mem
          (firstCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept (firstCopyInput base s) ∧
      t.regs.rsp = s.regs.rsp ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
        t.mem.read a = (firstCopyInput base s).mem.read a) := by
  obtain ⟨before, prepared, at32, _, _, _, _, _, noWrites⟩ := first_copy_prepare_w code cursor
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
  have setup := first_copy_setup_public code cursor
  refine ⟨t, child, ?_, completed, ?_, ?_, kept, ?_, frame⟩
  · simpa [firstCopyReady, Regs.set, at32.here] using (setup.append call.1).append childRun
  · exact pc.trans (first_copy_input_resume base s)
  · simpa [firstCopyInput, firstCopyReady, Regs.set] using copied
  · simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using sp


theorem second_copy_invoke_public {base stop : Address} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants}
    (code : LoopCode base stop) (cursor : Cursor base (33 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (entry : Discv5.Copy.X86_64.Entry grants (secondCopyInput base s))
    (outside : ¬(Discv5.Copy.X86_64.code (secondCopyInput base s)).Contains stop) :
    ∃ t child,
      Replay base stop s ((secondCopySetupTrace base ++ [⟨sitePC base (36 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ child.map copyObservation) t ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput base s) t child ∧
      t.rip = sitePC base (37 : Site) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput base s).mem
          (secondCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept (secondCopyInput base s) ∧
      t.regs.rsp = s.regs.rsp ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains a →
        t.mem.read a = (secondCopyInput base s).mem.read a) := by
  obtain ⟨before, prepared, at32, _, _, _, _, _, noWrites⟩ := second_copy_prepare_w code cursor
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
  have setup := second_copy_setup_public code cursor
  refine ⟨t, child, ?_, completed, ?_, ?_, kept, ?_, frame⟩
  · simpa [secondCopyReady, Regs.set, at32.here] using (setup.append call.1).append childRun
  · exact pc.trans (second_copy_input_resume base s)
  · simpa [secondCopyInput, secondCopyReady, Regs.set] using copied
  · simpa [secondCopyInput, secondCopyReady, Regs.set, BitVec.sub_add_cancel] using sp

theorem both_copies_public {base stop : Address} {s : Cpu}
    {firstGrants secondGrants : Discv5.Copy.X86_64.Grants}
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
    ∃ u t firstTrace secondTrace, Replay base stop s
      (((firstCopySetupTrace base ++ [⟨sitePC base (32 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ firstTrace.map copyObservation) ++
       ((secondCopySetupTrace base ++ [⟨sitePC base (36 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ secondTrace.map copyObservation)) t ∧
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
        t.mem.read a = (secondCopyInput base u).mem.read a) := by
  obtain ⟨u, firstTrace, firstRun, firstDone, pcU, copied1, kept1, spU, frame1⟩ :=
    first_copy_invoke_public code cursor targetCanonical firstEntry firstOutside
  have saved1 := first_copy_final_kept base s u kept1
  have at33 : Cursor base (33 : Site) u :=
    ⟨pcU, by simpa [cursor.live] using saved1.2.2.2.2.2.2,
      first_copy_final_image base s u cursor.loaded frame1 codeOutside callApart⟩
  obtain ⟨t, secondTrace, secondRun, secondDone, pcT, copied2, kept2, spT, frame2⟩ :=
    second_copy_invoke_public code at33 targetCanonical (secondEntry u firstTrace firstDone)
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
  refine ⟨u, t, firstTrace, secondTrace, ?_,
    firstDone, secondDone, pcT, spT.trans spU, saved2.1.trans saved1.1,
    saved2.2.1.trans saved1.2.2.2.1, saved2.2.2.1.trans saved1.2.2.2.2.1,
    saved2.2.2.2.1.trans saved1.2.2.2.2.2.1, liveT,
    ⟨pcT, liveT, imageT⟩, copied1, copied2, frame1, frame2⟩
  rw [spU] at secondRun
  exact firstRun.append secondRun

theorem both_copies_from_original_public {base stop : Address} {s : Cpu}
    {firstGrants secondGrants : Discv5.Copy.X86_64.Grants}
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
    ∃ u t firstTrace secondTrace, Replay base stop s
      (((firstCopySetupTrace base ++ [⟨sitePC base (32 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ firstTrace.map copyObservation) ++
       ((secondCopySetupTrace base ++ [⟨sitePC base (36 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ secondTrace.map copyObservation)) t ∧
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
        t.mem.read a = (secondCopyInput base u).mem.read a) := by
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
  obtain ⟨u, t, firstTrace, secondTrace, run, done1, done2, pc, sp, r14, r12, r13, r15,
      live, ct, copied1, copied2, frame1, frame2⟩ :=
    both_copies_public code cursor targetCanonical firstEntry outside parentFirstOutside parentCallApart
      secondCode secondActual secondStop
  exact ⟨u, t, firstTrace, secondTrace, run, done1, done2, ct, sp, r14, r12, r13, r15, copied1, copied2, frame1, frame2⟩


theorem selection_to_copies_public {stop : Address} {s u selectedState : Cpu}
    {selected : Address} {firstGrants secondGrants : Discv5.Copy.X86_64.Grants}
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
    ∃ a t firstTrace secondTrace, Replay s.rip stop selectedState
      (((firstCopySetupTrace s.rip ++ [⟨sitePC s.rip (32 : Site), 5, none, some (selectedState.regs.rsp - 8#64, 8)⟩]) ++ firstTrace.map copyObservation) ++
       ((secondCopySetupTrace s.rip ++ [⟨sitePC s.rip (36 : Site), 5, none, some (selectedState.regs.rsp - 8#64, 8)⟩]) ++ secondTrace.map copyObservation)) t ∧
      Discv5.Copy.X86_64.Entry firstGrants (firstCopyInput s.rip selectedState) ∧
      Discv5.Copy.X86_64.Entry secondGrants (secondCopyInput s.rip a) ∧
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
        t.mem.read q = (secondCopyInput s.rip a).mem.read q) := by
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
  obtain ⟨a, t, firstTrace, secondTrace, run, done1, done2, ct, sp, r14, r12, r13, r15,
      copied1, copied2, frame1, frame2⟩ :=
    both_copies_from_original_public code cursor copyCanonical entry1 entry2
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
  have liveA : a.ms = none := firstKept.2.2.2.2.2.2.trans cursor.live
  have actual2 := second_entry_from_original entry2 firstAbi.1 spA liveA frame1
    (by simpa [dest1] using copyFirstOutside) (by simpa [stack] using copyCallApart)
  exact ⟨a, t, firstTrace, secondTrace, run, entry1, actual2, done1, done2, ct, spA, a14, firstKept.2.2.1, sp, r14.trans chosen,
    r12, r13, r15, copied1, copied2, frame1, frame2⟩


theorem first_copy_inputs_public {base baseB : Address} {a b : Cpu}
    (baseEq : base = baseB)
    (dst : a.regs.r14 = b.regs.r14) (src : a.regs.rbx = b.regs.rbx)
    (stack : a.regs.rsp = b.regs.rsp) :
    Discv5.Copy.X86_64.PublicEq (firstCopyInput base a) (firstCopyInput baseB b) := by
  subst baseB
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [firstCopyInput, firstCopyReady, Regs.set] using dst
  · simpa [firstCopyInput, firstCopyReady, Regs.set] using src
  · simp [firstCopyInput, firstCopyReady, Regs.set]
  · simpa [firstCopyInput, firstCopyReady, Regs.set, stack]
  · rw [first_copy_input_resume, first_copy_input_resume]

theorem second_copy_inputs_public {base baseB : Address} {a b : Cpu}
    (baseEq : base = baseB)
    (dst : a.regs.r14 = b.regs.r14) (src : a.regs.rbp = b.regs.rbp)
    (stack : a.regs.rsp = b.regs.rsp) :
    Discv5.Copy.X86_64.PublicEq (secondCopyInput base a) (secondCopyInput baseB b) := by
  subst baseB
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [secondCopyInput, secondCopyReady, Regs.set, dst]
  · simpa [secondCopyInput, secondCopyReady, Regs.set] using src
  · simp [secondCopyInput, secondCopyReady, Regs.set]
  · simpa [secondCopyInput, secondCopyReady, Regs.set, stack]
  · rw [second_copy_input_resume, second_copy_input_resume]

theorem copy_after_selection_public {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s u v : Cpu}
    (p : StagePolicy authority g1 g2 stop s)
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) u.mem)
    (abi : Discv5.SessionFind.X86_64.ABI (findInput s) u)
    (cursor : Cursor s.rip (29 : Site) v)
    (chosen : v.regs.r14 = selectedAddress s) (memory : v.mem = u.mem)
    (kept : LoopKept u v) (df : v.flags.df = s.flags.df) :
    ∃ a t firstTrace secondTrace, Replay s.rip stop v
      (((firstCopySetupTrace s.rip ++ [⟨sitePC s.rip (32 : Site), 5, none, some (v.regs.rsp - 8#64, 8)⟩]) ++ firstTrace.map copyObservation) ++
       ((secondCopySetupTrace s.rip ++ [⟨sitePC s.rip (36 : Site), 5, none, some (v.regs.rsp - 8#64, 8)⟩]) ++ secondTrace.map copyObservation)) t ∧
      Discv5.Copy.X86_64.Entry g1 (firstCopyInput s.rip v) ∧
      Discv5.Copy.X86_64.Entry g2 (secondCopyInput s.rip a) ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) t secondTrace ∧
      Cursor s.rip (37 : Site) t ∧
      v.regs.rbx = s.regs.rsi ∧ v.regs.rbp = s.regs.rdx ∧ v.regs.rsp = (findInput s).regs.rsp + 8#64 ∧
      a.regs.rbp = s.regs.rdx ∧ a.regs.r14 = selectedAddress s ∧ a.regs.rsp = v.regs.rsp ∧
      t.regs.r14 = selectedAddress s ∧ t.regs.rsp = v.regs.rsp ∧
      t.regs.r12 = s.regs.rcx ∧ t.regs.r13 = s.regs.r8 ∧ t.regs.r15 = s.regs.rdi ∧
      (∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
        (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (findInput s).mem.read q) := by
  have dfActual : v.flags.df = (findInput s).flags.df :=
    df.trans (find_input_registers s).2.2.2.2.2.2.2.2.2.symm
  obtain ⟨a, t, tr1, tr2, run, e1, e2, done1, done2, ct, spA, a14, abp, sp, r14, r12, r13, r15,
      copied1, copied2, frame1, frame2⟩ :=
    selection_to_copies_public p.code cursor frame abi memory kept chosen dfActual p.copyCanonical p.firstEntry p.secondEntry
      p.copyOutside p.parentFirstOutside p.parentSecondOutside p.parentCallApart
      p.copyFirstOutside p.copyStackOutside p.copyCallApart
  have saved := find_input_registers s
  have vbx : v.regs.rbx = s.regs.rsi := kept.1.trans (abi.2.2.1.trans saved.2.2.2.2.2.1)
  have vbp : v.regs.rbp = s.regs.rdx := kept.2.1.trans (abi.2.2.2.1.trans saved.2.2.2.2.2.2.1)
  have vsp : v.regs.rsp = (findInput s).regs.rsp + 8#64 := kept.2.2.2.2.2.trans abi.2.1
  refine ⟨a, t, tr1, tr2, run, e1, e2, done1, done2, ct, vbx, vbp, vsp, abp.trans vbp,
    a14, spA, r14, sp, ?_, ?_, ?_, ?_⟩
  · exact r12.trans (kept.2.2.1.trans (abi.2.2.2.2.1.trans saved.2.2.2.2.2.2.2.1))
  · exact r13.trans (kept.2.2.2.1.trans (abi.2.2.2.2.2.1.trans saved.2.2.2.2.2.2.2.2.1))
  · exact r15.trans (kept.2.2.2.2.1.trans (abi.2.2.2.2.2.2.2.1.trans saved.2.2.2.2.1))
  · intro q outside away dest1 dest2
    have stackV : v.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [vsp]; exact BitVec.add_sub_cancel _ _
    have stackA : a.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [spA]; exact stackV
    rw [second_copy_final_read s.rip a t q frame2 dest2 (by simpa [stackA] using away)]
    rw [first_copy_final_read s.rip v a q frame1 dest1 (by simpa [stackV] using away)]
    rw [memory, frame q outside]

theorem paired_copy_public {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b ua ub va vb : Cpu}
    (pa : StagePolicy aa a1 a2 sa a) (pb : StagePolicy ab b1 b2 sb b)
    (pub : PublicInputs a b)
    (frameA : Discv5.SessionFind.X86_64.Frame (findInput a) ua.mem)
    (frameB : Discv5.SessionFind.X86_64.Frame (findInput b) ub.mem)
    (abiA : Discv5.SessionFind.X86_64.ABI (findInput a) ua)
    (abiB : Discv5.SessionFind.X86_64.ABI (findInput b) ub)
    (cursorA : Cursor a.rip (29 : Site) va) (cursorB : Cursor b.rip (29 : Site) vb)
    (selectedA : va.regs.r14 = selectedAddress a) (selectedB : vb.regs.r14 = selectedAddress b)
    (memA : va.mem = ua.mem) (memB : vb.mem = ub.mem)
    (keptA : LoopKept ua va) (keptB : LoopKept ub vb)
    (dfA : va.flags.df = a.flags.df) (dfB : vb.flags.df = b.flags.df) :
    ∃ (xa xb ta tb : Cpu) (events : List Access),
      Replay a.rip sa va events ta ∧ Replay b.rip sb vb events tb ∧
      Cursor a.rip (37 : Site) ta ∧ Cursor b.rip (37 : Site) tb ∧
      ta.regs.r14 = selectedAddress a ∧ tb.regs.r14 = selectedAddress b ∧
      ta.regs.rsp = va.regs.rsp ∧ tb.regs.rsp = vb.regs.rsp ∧
      ta.regs.r12 = a.regs.rcx ∧ tb.regs.r12 = b.regs.rcx ∧
      ta.regs.r13 = a.regs.r8 ∧ tb.regs.r13 = b.regs.r8 ∧
      ta.regs.r15 = a.regs.rdi ∧ tb.regs.r15 = b.regs.rdi ∧
      xa.regs.r14 = selectedAddress a ∧ xb.regs.r14 = selectedAddress b ∧
      (∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput a)).Contains q →
        (∀ j < 8, q ≠ (findInput a).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput a.rip va)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput a.rip xa)).Contains q →
        ta.mem.read q = (findInput a).mem.read q) ∧
      (∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput b)).Contains q →
        (∀ j < 8, q ≠ (findInput b).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput b.rip vb)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput b.rip xb)).Contains q →
        tb.mem.read q = (findInput b).mem.read q) := by
  obtain ⟨xa, ta, aFirst, aSecond, runA, ae1, ae2, ad1, ad2, ctA,
    vbxA, vbpA, vspA, xbpA, x14A, xspA, t14A, tspA, t12A, t13A, t15A, frameFinalA⟩ :=
      copy_after_selection_public pa frameA abiA cursorA selectedA memA keptA dfA
  obtain ⟨xb, tb, bFirst, bSecond, runB, be1, be2, bd1, bd2, ctB,
    vbxB, vbpB, vspB, xbpB, x14B, xspB, t14B, tspB, t12B, t13B, t15B, frameFinalB⟩ :=
      copy_after_selection_public pb frameB abiB cursorB selectedB memB keptB dfB
  have address := public_selected_address a b pub
  have v14 : va.regs.r14 = vb.regs.r14 := selectedA.trans (address.trans selectedB.symm)
  have vbx : va.regs.rbx = vb.regs.rbx := vbxA.trans (pub.id.trans vbxB.symm)
  have vsp : va.regs.rsp = vb.regs.rsp := by
    rw [vspA, vspB, (find_input_registers a).1, (find_input_registers b).1, pub.sp]
  have x14 : xa.regs.r14 = xb.regs.r14 := x14A.trans (address.trans x14B.symm)
  have xbp : xa.regs.rbp = xb.regs.rbp := xbpA.trans (pub.endpoint.trans xbpB.symm)
  have xsp : xa.regs.rsp = xb.regs.rsp := xspA.trans (vsp.trans xspB.symm)
  have same1 := (X86_64.discv5_copy.equal.publicTrace a1 b1 _ _ xa xb aFirst bFirst
    ae1 be1 (first_copy_inputs_public pub.pc v14 vbx vsp) ad1 bd1).1
  have same2 := (X86_64.discv5_copy.equal.publicTrace a2 b2 _ _ ta tb aSecond bSecond
    ae2 be2 (second_copy_inputs_public pub.pc x14 xbp xsp) ad2 bd2).1
  refine ⟨xa, xb, ta, tb, _, runA, ?_, ctA, ctB, t14A, t14B, tspA, tspB, t12A, t12B, t13A, t13B, t15A, t15B, x14A, x14B, frameFinalA, frameFinalB⟩
  rw [pub.pc, vsp, same1, same2]
  exact runB

end Discv5.SessionPut.X86_64
