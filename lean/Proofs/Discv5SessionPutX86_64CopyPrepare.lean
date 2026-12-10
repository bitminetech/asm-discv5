import Proofs.Discv5SessionPutX86_64FindReturn
import Proofs.Discv5SessionPutX86_64CopyCall
import Proofs.Discv5SessionPutX86_64Calls
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def firstCopyReady (base : Address) (s : Cpu) : Cpu :=
  let a := {s with regs := s.regs.set .rdi s.regs.r14, rip := sitePC base (30 : Site)}
  let b := {a with regs := a.regs.set .rsi a.regs.rbx, rip := sitePC base (31 : Site)}
  {b with regs := b.regs.set .rdx 32#64, rip := sitePC base (32 : Site)}

theorem first_copy_prepare {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s) :
    ∃ events, Replay base stop s events (firstCopyReady base s) ∧
      Cursor base (32 : Site) (firstCopyReady base s) ∧
      (firstCopyReady base s).regs.rdi = s.regs.r14 ∧
      (firstCopyReady base s).regs.rsi = s.regs.rbx ∧
      (firstCopyReady base s).regs.rdx = 32#64 ∧
      (firstCopyReady base s).mem = s.mem ∧ LoopKept s (firstCopyReady base s) := by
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
  simp [firstCopyReady, a, b, c, Regs.set, LoopKept]


def firstCopyInput (base : Address) (s : Cpu) : Cpu :=
  let ready := firstCopyReady base s
  {ready with
    mem := ready.mem.writeSize .q (ready.regs.rsp - 8#64) (sitePC base (33 : Site)),
    regs := ready.regs.set .rsp (ready.regs.rsp - 8#64), rip := copyTarget base}

theorem first_copy_input_resume (base : Address) (s : Cpu) :
    Discv5.Copy.X86_64.continuation (firstCopyInput base s) = sitePC base (33 : Site) := by
  unfold Discv5.Copy.X86_64.continuation firstCopyInput
  simp only [Regs.set]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem first_copy_invoke {base stop : Address} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants}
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
        t.mem.read a = (firstCopyInput base s).mem.read a) := by
  obtain ⟨before, prepared, at32, facts⟩ := first_copy_prepare code cursor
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
    (prepared.append call.1).append childRun, completed, ?_, ?_, kept, ?_, frame⟩
  · exact pc.trans (first_copy_input_resume base s)
  · simpa [firstCopyInput, firstCopyReady, Regs.set] using copied
  · simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using sp


def secondCopyReady (base : Address) (s : Cpu) : Cpu :=
  let a := {s with regs := s.regs.set .rdi (s.regs.r14 + 32#64), rip := sitePC base (34 : Site)}
  let b := {a with regs := a.regs.set .rsi a.regs.rbp, rip := sitePC base (35 : Site)}
  {b with regs := b.regs.set .rdx 32#64, rip := sitePC base (36 : Site)}

theorem second_copy_prepare {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (33 : Site) s) :
    ∃ events, Replay base stop s events (secondCopyReady base s) ∧
      Cursor base (36 : Site) (secondCopyReady base s) ∧
      (secondCopyReady base s).regs.rdi = s.regs.r14 + 32#64 ∧
      (secondCopyReady base s).regs.rsi = s.regs.rbp ∧
      (secondCopyReady base s).regs.rdx = 32#64 ∧
      (secondCopyReady base s).mem = s.mem ∧ LoopKept s (secondCopyReady base s) := by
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
  simp [secondCopyReady, a, b, c, Regs.set, LoopKept]

def secondCopyInput (base : Address) (s : Cpu) : Cpu :=
  let ready := secondCopyReady base s
  {ready with
    mem := ready.mem.writeSize .q (ready.regs.rsp - 8#64) (sitePC base (37 : Site)),
    regs := ready.regs.set .rsp (ready.regs.rsp - 8#64), rip := copyTarget base}

theorem second_copy_input_resume (base : Address) (s : Cpu) :
    Discv5.Copy.X86_64.continuation (secondCopyInput base s) = sitePC base (37 : Site) := by
  unfold Discv5.Copy.X86_64.continuation secondCopyInput
  simp only [Regs.set]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem second_copy_invoke {base stop : Address} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants}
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
        t.mem.read a = (secondCopyInput base s).mem.read a) := by
  obtain ⟨before, prepared, at32, facts⟩ := second_copy_prepare code cursor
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
    (prepared.append call.1).append childRun, completed, ?_, ?_, kept, ?_, frame⟩
  · exact pc.trans (second_copy_input_resume base s)
  · simpa [secondCopyInput, secondCopyReady, Regs.set] using copied
  · simpa [secondCopyInput, secondCopyReady, Regs.set, BitVec.sub_add_cancel] using sp




theorem first_copy_final_read (base : Address) (s t : Cpu) (q : Address)
    (frame : ∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
      t.mem.read a = (firstCopyInput base s).mem.read a)
    (outside : ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q)
    (callApart : ∀ j < 8, q ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    t.mem.read q = s.mem.read q := by
  rw [frame q outside]
  unfold firstCopyInput firstCopyReady
  simp only [Regs.set]
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact callApart

theorem first_copy_final_image (base : Address) (s t : Cpu)
    (loaded : ImageLoaded base s.mem)
    (frame : ∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
      t.mem.read a = (firstCopyInput base s).mem.read a)
    (outside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (callApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    ImageLoaded base t.mem := by
  change memoryImage base t.mem = Image.x86_64
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  have bound : i < Image.x86_64.length := by simpa using inside
  rw [first_copy_final_read base s t _ frame (outside i bound) (callApart i bound)]

theorem first_copy_final_kept (base : Address) (s t : Cpu)
    (kept : Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept (firstCopyInput base s)) :
    t.regs.r14 = s.regs.r14 ∧ t.regs.rbx = s.regs.rbx ∧
    t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r15 = s.regs.r15 ∧ t.ms = s.ms := by
  have h14 := congrArg (fun x : Cpu => x.regs.r14) kept
  have hb := congrArg (fun x : Cpu => x.regs.rbx) kept
  have hp := congrArg (fun x : Cpu => x.regs.rbp) kept
  have h12 := congrArg (fun x : Cpu => x.regs.r12) kept
  have h13 := congrArg (fun x : Cpu => x.regs.r13) kept
  have h15 := congrArg (fun x : Cpu => x.regs.r15) kept
  have hm := congrArg (fun x : Cpu => x.ms) kept
  simpa [Discv5.Copy.X86_64.kept, firstCopyInput, firstCopyReady, Regs.set] using
    And.intro h14 (And.intro hb (And.intro hp (And.intro h12 (And.intro h13 (And.intro h15 hm)))))


theorem second_copy_final_read (base : Address) (s t : Cpu) (q : Address)
    (frame : ∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains a →
      t.mem.read a = (secondCopyInput base s).mem.read a)
    (outside : ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains q)
    (callApart : ∀ j < 8, q ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    t.mem.read q = s.mem.read q := by
  rw [frame q outside]
  unfold secondCopyInput secondCopyReady
  simp only [Regs.set]
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact callApart

theorem second_copy_final_image (base : Address) (s t : Cpu)
    (loaded : ImageLoaded base s.mem)
    (frame : ∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains a →
      t.mem.read a = (secondCopyInput base s).mem.read a)
    (outside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (callApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    ImageLoaded base t.mem := by
  change memoryImage base t.mem = Image.x86_64
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  have bound : i < Image.x86_64.length := by simpa using inside
  rw [second_copy_final_read base s t _ frame (outside i bound) (callApart i bound)]

theorem second_copy_final_kept (base : Address) (s t : Cpu)
    (kept : Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept (secondCopyInput base s)) :
    t.regs.r14 = s.regs.r14 ∧ t.regs.rbx = s.regs.rbx ∧
    t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r15 = s.regs.r15 ∧ t.ms = s.ms := by
  have h14 := congrArg (fun x : Cpu => x.regs.r14) kept
  have hb := congrArg (fun x : Cpu => x.regs.rbx) kept
  have hp := congrArg (fun x : Cpu => x.regs.rbp) kept
  have h12 := congrArg (fun x : Cpu => x.regs.r12) kept
  have h13 := congrArg (fun x : Cpu => x.regs.r13) kept
  have h15 := congrArg (fun x : Cpu => x.regs.r15) kept
  have hm := congrArg (fun x : Cpu => x.ms) kept
  simpa [Discv5.Copy.X86_64.kept, secondCopyInput, secondCopyReady, Regs.set] using
    And.intro h14 (And.intro hb (And.intro hp (And.intro h12 (And.intro h13 (And.intro h15 hm)))))



theorem both_copies {base stop : Address} {s : Cpu}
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
        t.mem.read a = (secondCopyInput base u).mem.read a) := by
  obtain ⟨u, before, firstTrace, firstRun, firstDone, pcU, copied1, kept1, spU, frame1⟩ :=
    first_copy_invoke code cursor targetCanonical firstEntry firstOutside
  have saved1 := first_copy_final_kept base s u kept1
  have at33 : Cursor base (33 : Site) u :=
    ⟨pcU, by simpa [cursor.live] using saved1.2.2.2.2.2.2,
      first_copy_final_image base s u cursor.loaded frame1 codeOutside callApart⟩
  obtain ⟨t, later, secondTrace, secondRun, secondDone, pcT, copied2, kept2, spT, frame2⟩ :=
    second_copy_invoke code at33 targetCanonical (secondEntry u firstTrace firstDone)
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
  exact ⟨u, t, before ++ later, firstTrace, secondTrace, firstRun.append secondRun,
    firstDone, secondDone, pcT, spT.trans spU, saved2.1.trans saved1.1,
    saved2.2.1.trans saved1.2.2.2.1, saved2.2.2.1.trans saved1.2.2.2.2.1,
    saved2.2.2.2.1.trans saved1.2.2.2.2.2.1, liveT,
    ⟨pcT, liveT, imageT⟩, copied1, copied2, frame1, frame2⟩

end Discv5.SessionPut.X86_64
