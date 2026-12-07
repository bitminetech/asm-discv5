import Proofs.Discv5ShellEndpointX86_64Mapped

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (memory sitePC branch clearedRax)

set_option maxRecDepth 7500
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def direct (profile : Profile) (s : Cpu) : Prop := family profile s = 2#64
instance (profile : Profile) (s : Cpu) : Decidable (direct profile s) := inferInstanceAs (Decidable (_ = _))

def isV6 (profile : Profile) (s : Cpu) : Prop := family profile s = inet6 profile
instance (profile : Profile) (s : Cpu) : Decidable (isV6 profile s) := inferInstanceAs (Decidable (_ = _))

def nativeMemory (profile : Profile) (s : Cpu) : Mem :=
  if direct profile s then memory4 s (s.mem.readSize .d (input s+4#64))
  else if isV6 profile s then
    if lowPrefix s && mappedTag s then memory4 s (s.mem.readSize .d (input s+20#64))
    else memory6 s
  else portMemory s

def nativeStatus (profile : Profile) (s : Cpu) : Address :=
  if direct profile s ∨ isV6 profile s then 1 else 0

def familyTrace (off : Nat) (s : Cpu) : List Access := [plain s off 3, plain s (off+3) 2]

def suffix (profile : Profile) (s : Cpu) : List Access :=
  let k := dispatchPC profile
  let p := v6Start profile
  familyTrace k s ++
  if direct profile s then [reading s (k+5) 3 4 4, plain s (k+8) 2] ++ trace4 profile s
  else familyTrace (v6Check profile) s ++
    if isV6 profile s then
      [reading s p 4 8 8, reading s (p+4) 4 16 2, plain s (p+8) 3, plain s (p+11) 2] ++
      if lowPrefix s then
        [reading s (p+13) 5 18 2, plain s (p+18) 2] ++
        if mappedTag s then [reading s (mappedLoad profile) 3 20 4] ++ trace4 profile s
        else trace6 profile s
      else trace6 profile s
    else [plain s (rejectPC profile) 2, returning s (rejectPC profile+2)]

def nativeTrace (profile : Profile) (s : Cpu) : List Access := prepareTrace profile s ++ suffix profile s

structure Facts (profile : Profile) (s t : Cpu) (trace : List Access) : Prop where
  completed : Completed profile s.rip (continuation s) s trace t
  observations : trace = nativeTrace profile s
  mem : t.mem = nativeMemory profile s
  status : t.regs.rax = nativeStatus profile s
  frame : Frame s t.mem
  abi : Preserved s t
  effects : Effects s t

theorem family_narrow (profile : Profile) (s : Cpu) : Value.trunc .d (family profile s) = family profile s := by
  unfold family
  split
  · exact narrow_read _ _ .b .d (by decide)
  · exact narrow_read _ _ .w .d (by decide)

theorem family_flag (profile : Profile) (s : Cpu) (f : Flags) (v : Address)
    (small : Value.trunc .d v = v) :
    (Flags.sub .d (Value.trunc .d (family profile s)) (Value.trunc .d v) f).zf =
      (family profile s == v) := by
  rw [family_narrow, small, Discv5.IPLAN.X86_64.sub_zf_d]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have bridge := congrArg (BitVec.zeroExtend 64) h
    rwa [← Discv5.IPLAN.X86_64.low32, ← Discv5.IPLAN.X86_64.low32, family_narrow, small] at bridge
  · intro h
    rw [h]

theorem compare_route {profile : Profile} {g : Grants} {s t : Cpu} {off target : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (stable : Stable s t)
    (fam : t.regs.rcx = family profile s) (v : Address) (small : Value.trunc .d v = v)
    (ahead : off+3+2 ≤ target) (fit : target < (image profile).length)
    (cmpAt : At profile off (compareFamily v))
    (branchAt : At profile (off+3) (branch (BitVec.ofNat 64 (target-(off+3+2))))) :
    let flags := Flags.sub .d (t.getReg .d .rcx) (Value.trunc .d v) t.flags
    let dest := if family profile s = v then off+3+2 else target
    let final := setFlagsAt t flags (sitePC s.rip dest)
    Cursor profile s dest final ∧ Stable s final ∧
      Segment profile s.rip (continuation s) t (familyTrace off s) final := by
  dsimp only
  obtain ⟨mid, compared⟩ := compare_family entry cur v cmpAt
  have cond : (!mid.state.flags.zf : Bool) = !(family profile s == v) := by
    change (!(Flags.sub .d (Value.trunc .d t.regs.rcx) (Value.trunc .d v) t.flags).zf : Bool) = _
    rw [fam, family_flag _ _ _ _ small]
  obtain ⟨next, jumped⟩ := branch_ne entry mid ahead fit (!(family profile s == v)) branchAt cond
  by_cases yes : family profile s = v
  · simp only [yes, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, if_pos] at next jumped ⊢
    exact ⟨next, stable.flags _ _ rfl, compared.append jumped⟩
  · have no : (family profile s == v) = false := by simpa using yes
    simp only [no, Bool.not_false, if_true, if_neg yes] at next jumped ⊢
    exact ⟨next, stable.flags _ _ rfl, compared.append jumped⟩

theorem native_run {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s) :
    ∃ final trace, Facts profile s final trace := by
  obtain ⟨first, prep⟩ := prepare entry
  let pc := dispatchPC profile
  let test6 := v6Check profile
  have firstA : At profile pc (compareFamily 2) := by cases profile <;> decide +kernel
  have firstB : At profile (pc+3) (branch (BitVec.ofNat 64 (test6-(pc+3+2)))) := by cases profile <;> decide +kernel
  have fwd : pc+3+2 ≤ test6 := by cases profile <;> decide
  have fit : test6 < (image profile).length := by cases profile <;> decide
  obtain ⟨next, same, seen⟩ := compare_route entry first (stable_dispatch profile s) rfl 2 rfl fwd fit firstA firstB
  by_cases four : direct profile s
  · have yes : family profile s = 2 := four
    simp only [if_pos yes] at next same seen
    have readAt : At profile (pc+3+2) ⟨.mov .d (.reg .rdx) (memory .rdi 4),3⟩ := by cases profile <;> decide +kernel
    obtain ⟨loaded, r⟩ := load entry next .rdx .d 4 3 same.input (by decide) readAt
    have jmpAt : At profile (pc+3+2+3)
        ⟨.jmp (.rel (BitVec.ofNat 64 (finish4PC profile-(pc+3+2+3+2)))),2⟩ := by cases profile <;> decide +kernel
    have ahead : pc+3+2+3+2 ≤ finish4PC profile := by cases profile <;> decide
    have valid : finish4PC profile < (image profile).length := by cases profile <;> decide
    obtain ⟨out, j⟩ := jump entry loaded ahead valid jmpAt
    have stable : Stable s out.state := (same.reg .rdx (.inr (.inr rfl)) _ _).rip _
    obtain ⟨t, ended, frameMem, status, frame, abi, effects⟩ := (finish4 entry out stable rfl).proved
    have exactIP : out.state.getReg .d .rdx = s.mem.readSize .d (input s+4#64) := by
      change Value.trunc .d (Value.trunc .d (s.mem.readSize .d (input s+4#64))) = _
      rw [Value.trunc_trunc, narrow_read _ _ .d .d (by decide)]
    have path := (prep.append (seen.append (r.append (j.append ended)))).finish abi.2.1
    refine ⟨t, _, path, ?_, ?_, ?_, frame, abi, effects⟩
    · simp only [nativeTrace, suffix, if_pos four, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd] <;> rfl
    · simpa only [nativeMemory, if_pos four, exactIP] using frameMem
    · simpa only [nativeStatus, if_pos (Or.inl four : direct profile s ∨ isV6 profile s)] using status
  · have no : family profile s ≠ 2 := four
    simp only [if_neg no] at next same seen
    have checkA : At profile test6 (compareFamily (inet6 profile)) := by cases profile <;> decide +kernel
    have checkB : At profile (test6+3) (branch (BitVec.ofNat 64 (rejectPC profile-(test6+3+2)))) := by cases profile <;> decide +kernel
    have ahead : test6+3+2 ≤ rejectPC profile := by cases profile <;> decide
    have valid : rejectPC profile < (image profile).length := by cases profile <;> decide
    have small : Value.trunc .d (inet6 profile) = inet6 profile := by cases profile <;> decide
    obtain ⟨chosen, kept, classified⟩ := compare_route entry next same rfl (inet6 profile) small ahead valid checkA checkB
    by_cases six : isV6 profile s
    · have yes : family profile s = inet6 profile := six
      simp only [if_pos yes] at chosen kept classified
      let start := v6Start profile
      have startEq : test6+3+2 = start := by cases profile <;> decide
      rw [startEq] at chosen kept classified
      have firstLoad : At profile start ⟨.mov .q (.reg .rdx) (memory .rdi 8),4⟩ := by cases profile <;> decide +kernel
      have secondLoad : At profile (start+4) ⟨.movx .zero .d .w .rcx (memory .rdi 16),4⟩ := by cases profile <;> decide +kernel
      have mergeAt : At profile (start+4+4) mergePrefix := by cases profile <;> decide +kernel
      obtain ⟨lo, a⟩ := load entry chosen .rdx .q 8 4 kept.input (by decide) firstLoad
      obtain ⟨hi, b⟩ := load_zero entry lo .w 16 4 kept.input (by decide) secondLoad
      have hiValue : hi.state.regs.rcx = s.mem.readSize .w (input s+16#64) := by
        change Value.trunc .d (Value.trunc .w (s.mem.readSize .w (input s+16#64))) = _
        rw [narrow_read _ _ .w .w (by decide), narrow_read _ _ .w .d (by decide)]
      have st : Stable s hi.state := (kept.reg .rdx (.inr (.inr rfl)) _ _).reg .rcx (.inr (.inl rfl)) _ _
      obtain ⟨joined, secure, flag, c⟩ := merge entry hi st rfl hiValue mergeAt
      have prefixJump : At profile (start+4+4+3)
          (branch (BitVec.ofNat 64 (finish6PC profile-(start+4+4+3+2)))) := by cases profile <;> decide +kernel
      have v6Ahead : start+4+4+3+2 ≤ finish6PC profile := by cases profile <;> decide
      have v6Valid : finish6PC profile < (image profile).length := by cases profile <;> decide
      obtain ⟨afterPrefix, d⟩ := branch_ne entry joined v6Ahead v6Valid (!(lowPrefix s)) prefixJump (congrArg Bool.not flag)
      have enterPath := prep.append (seen.append (classified.append (a.append (b.append c))))
      by_cases low : lowPrefix s = true
      · simp only [low, Bool.not_true, Bool.false_eq_true, if_false] at afterPrefix d
        have mark : At profile (start+4+4+3+2) compareMarker := by cases profile <;> decide +kernel
        obtain ⟨marked, stableMarked, flagMarker, e⟩ := check_marker entry afterPrefix (secure.rip _) mark
        have markerJump : At profile (start+4+4+3+2+5)
            (branch (BitVec.ofNat 64 (finish6PC profile-(start+4+4+3+2+5+2)))) := by cases profile <;> decide +kernel
        have markerAhead : start+4+4+3+2+5+2 ≤ finish6PC profile := by cases profile <;> decide
        obtain ⟨routing, m⟩ := branch_ne entry marked markerAhead v6Valid (!(mappedTag s)) markerJump (congrArg Bool.not flagMarker)
        by_cases yesMap : mappedTag s = true
        · simp only [yesMap, Bool.not_true, Bool.false_eq_true, if_false] at routing m
          have atMapped : start+4+4+3+2+5+2 = mappedLoad profile := by cases profile <;> decide
          rw [atMapped] at routing m
          have mappedAt : At profile (mappedLoad profile) ⟨.mov .d (.reg .rdx) (memory .rdi 20),3⟩ := by cases profile <;> decide +kernel
          obtain ⟨loaded, l⟩ := load entry routing .rdx .d 20 3 stableMarked.input (by decide) mappedAt
          have ready : mappedLoad profile+3 = finish4PC profile := by cases profile <;> decide
          rw [ready] at loaded l
          have st4 : Stable s loaded.state := (stableMarked.rip _).reg .rdx (.inr (.inr rfl)) _ _
          obtain ⟨t, ending, finalMem, status, frame, abi, effects⟩ := (finish4 entry loaded st4 rfl).proved
          have exactIP : loaded.state.getReg .d .rdx = s.mem.readSize .d (input s+20#64) := by
            change Value.trunc .d (Value.trunc .d (s.mem.readSize .d (input s+20#64))) = _
            rw [Value.trunc_trunc, narrow_read _ _ .d .d (by decide)]
          have path := (enterPath.append (d.append (e.append (m.append (l.append ending))))).finish abi.2.1
          refine ⟨t, _, path, ?_, ?_, ?_, frame, abi, effects⟩
          · simp only [nativeTrace, suffix, if_neg four, if_pos six, low, yesMap, if_true,
              List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd] <;> rfl
          · simpa only [nativeMemory, if_neg four, if_pos six, low, yesMap, Bool.and_self, if_true, exactIP] using finalMem
          · simpa only [nativeStatus, if_pos (Or.inr six : direct profile s ∨ isV6 profile s)] using status
        · have neg : mappedTag s = false := Bool.eq_false_iff.mpr yesMap
          simp only [neg, Bool.not_false, if_true] at routing m
          obtain ⟨t, finishing, finalMem, status, frame, abi, effects⟩ := (finish6 entry routing (stableMarked.rip _) rfl).proved
          have path := (enterPath.append (d.append (e.append (m.append finishing)))).finish abi.2.1
          refine ⟨t, _, path, ?_, ?_, ?_, frame, abi, effects⟩
          · simp only [nativeTrace, suffix, if_neg four, if_pos six, low, neg, if_true, if_false, Bool.false_eq_true,
              List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd] <;> rfl
          · simpa [nativeMemory, four, six, low, neg] using finalMem
          · simpa only [nativeStatus, if_pos (Or.inr six : direct profile s ∨ isV6 profile s)] using status
      · have neg : lowPrefix s = false := Bool.eq_false_iff.mpr low
        simp only [neg, Bool.not_false, if_true] at afterPrefix d
        obtain ⟨t, finishing, finalMem, status, frame, abi, effects⟩ := (finish6 entry afterPrefix (secure.rip _) rfl).proved
        have path := (enterPath.append (d.append finishing)).finish abi.2.1
        refine ⟨t, _, path, ?_, ?_, ?_, frame, abi, effects⟩
        · simp only [nativeTrace, suffix, if_neg four, if_pos six, neg, if_false, Bool.false_eq_true,
            List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd] <;> rfl
        · simpa [nativeMemory, four, six, neg] using finalMem
        · simpa only [nativeStatus, if_pos (Or.inr six : direct profile s ∨ isV6 profile s)] using status
    · have neg : family profile s ≠ inet6 profile := six
      simp only [if_neg neg] at chosen kept classified
      have z : At profile (rejectPC profile) Discv5.ShellSockaddr.X86_64.zeroRax := by cases profile <;> decide +kernel
      have ret : At profile (rejectPC profile+2) ⟨.ret,1⟩ := by cases profile <;> decide +kernel
      obtain ⟨returning, clear⟩ := xor_rax entry chosen z
      have after : Stable s returning.state := by
        refine ⟨?_, kept.effects⟩
        intro r h0 h1 h2
        change (chosen.state.regs.set .rax 0).get r = _
        rw [Regs.get_set_ne _ _ _ _ (Ne.symm h0)]
        exact kept.regs r h0 h1 h2
      obtain ⟨abi, effects⟩ := after.returned returning.live
      have finish := return_step entry returning ret after.stack
      have path := (prep.append (seen.append (classified.append (clear.append finish)))).finish abi.2.1
      refine ⟨_, _, path, ?_, ?_, ?_, returning.frame, abi, effects⟩
      · simp only [nativeTrace, suffix, if_neg four, if_neg six, List.append_assoc, List.cons_append, List.nil_append] <;> rfl
      · simp only [nativeMemory, if_neg four, if_neg six]
        rfl
      · rw [nativeStatus, if_neg (fun h => h.elim four six)]
        rfl

end Discv5.ShellEndpoint.X86_64
