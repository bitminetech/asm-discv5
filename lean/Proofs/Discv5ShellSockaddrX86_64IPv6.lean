import Proofs.Discv5ShellSockaddrX86_64Paths

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6500
set_option maxHeartbeats 8000000

theorem ipv6 {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s)
    (family6 : family s = 6#64) : ResultPath profile s (v6Trace profile s) (v6Memory profile s) 28 := by
  obtain ⟨ready, initial⟩ := prepare entry
  have firstA : At profile 30 (cmp .rsi 4) := by cases profile <;> decide +kernel
  have firstB : At profile 34 (branch (BitVec.ofNat 64 (v6Check profile-36))) := by cases profile <;> decide +kernel
  have firstBound : v6Check profile < profile.image.length := by cases profile <;> decide
  have firstForward : 36 ≤ v6Check profile := by cases profile <;> decide
  obtain ⟨afterFirst, a⟩ := cmp_branch entry ready .rsi 4 firstForward firstA firstB firstBound
  have choose1 : (cleared s).regs.get .rsi ≠ 4 := by
    change family s ≠ 4#64
    rw [family6]
    decide
  simp only [if_neg choose1] at afterFirst a
  have checkA : At profile (v6Check profile) (cmp .rsi 6) := by cases profile <;> decide +kernel
  have checkB : At profile (v6Check profile+4)
      (branch (BitVec.ofNat 64 (failure profile-(v6Check profile+6)))) := by cases profile <;> decide +kernel
  have failBound : failure profile < profile.image.length := by cases profile <;> decide
  have failForward : v6Check profile+6 ≤ failure profile := by cases profile <;> decide
  have matched : afterFirst.state.regs.get .rsi = 6 := family6
  obtain ⟨headed, b⟩ := cmp_branch entry afterFirst .rsi 6 failForward checkA checkB failBound
  simp only [if_pos matched] at headed b
  have startHeader : v6Check profile+6 = headerOffset profile true := by cases profile <;> decide
  rw [startHeader] at headed b
  obtain ⟨port, h⟩ := header_step true entry headed rfl
  have portAt : At profile (v6Port profile) storePort := by cases profile <;> decide +kernel
  obtain ⟨choice, w⟩ := store entry port .w (.reg .r9) (.inl ⟨_, rfl⟩) 2 5 rfl (by decide) portAt
  have before := initial.append (a.append (b.append (h.append w)))
  have testAt : At profile (v6Port profile+5) (cmp .r8 6) := by cases profile <;> decide +kernel
  have branchAt : At profile (v6Port profile+5+4)
      (branch (BitVec.ofNat 64 (mappedCheck profile-(v6Port profile+5+6)))) := by cases profile <;> decide +kernel
  have mapBound : mappedCheck profile < profile.image.length := by cases profile <;> decide
  have mapForward : v6Port profile+5+6 ≤ mappedCheck profile := by cases profile <;> decide
  obtain ⟨ip, ipBranch⟩ := cmp_branch entry choice .r8 6 mapForward testAt branchAt mapBound
  by_cases six : tag s = 6#64
  · have tag6 : choice.state.regs.get .r8 = 6 := six
    simp only [if_pos tag6] at ip ipBranch
    let first := v6Port profile+5+6
    have ld1 : At profile first ⟨.mov .q (.reg .rcx) (memory .rdi 16), 4⟩ := by cases profile <;> decide +kernel
    have st1 : At profile (first+4) ⟨.mov .q (memory .rdx 8) (.reg .rcx), 4⟩ := by cases profile <;> decide +kernel
    have ld2 : At profile (first+4+4) ⟨.mov .q (.reg .rcx) (memory .rdi 24), 4⟩ := by cases profile <;> decide +kernel
    have st2 : At profile (first+4+4+4) ⟨.mov .q (memory .rdx 16) (.reg .rcx), 4⟩ := by cases profile <;> decide +kernel
    have lenAt : At profile (first+4+4+4+4) (setLength 28) := by cases profile <;> decide +kernel
    have retAt : At profile (first+4+4+4+4+5) ⟨.ret, 1⟩ := by cases profile <;> decide +kernel
    obtain ⟨regLo, l1⟩ := load entry ip .rcx .q 16 4 rfl (by decide) ld1
    obtain ⟨memLo, w1⟩ := store entry regLo .q (.reg .rcx) (.inl ⟨_,rfl⟩) 8 4 rfl (by decide) st1
    obtain ⟨regHi, l2⟩ := load entry memLo .rcx .q 24 4 rfl (by decide) ld2
    obtain ⟨memHi, w2⟩ := store entry regHi .q (.reg .rcx) (.inl ⟨_,rfl⟩) 16 4 rfl (by decide) st2
    obtain ⟨ret, k⟩ := length_reg entry memHi 28 lenAt
    have stop := return_step entry ret retAt rfl
    have path := (before.append (ipBranch.append (l1.append (w1.append (l2.append (w2.append
      (k.append stop))))))).finish rfl
    have normalized : Completed profile s.rip (continuation s) s (v6Trace profile s)
        { ret.state with regs := ret.state.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s } := by
      simpa only [v6Trace, if_pos six, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using path
    refine ⟨⟨_, normalized, ret.frame, ?_, rfl, ⟨entry.running,rfl,rfl,?_⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
    · rw [v6Memory, if_pos six]
      simp only [Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q, putReg,
        putMem, Regs.get_set_same]
      rfl
    · prove_callee_frame
  · have four : tag s = 4#64 := entry.typedTag.resolve_right six
    have tagNot6 : choice.state.regs.get .r8 ≠ 6 := six
    simp only [if_neg tagNot6] at ip ipBranch
    have cmpAt : At profile (mappedCheck profile) (cmp .r8 4) := by cases profile <;> decide +kernel
    have jumpAt : At profile (mappedCheck profile+4)
        (branch (BitVec.ofNat 64 (failure profile-(mappedCheck profile+6)))) := by cases profile <;> decide +kernel
    have forward : mappedCheck profile+6 ≤ failure profile := by cases profile <;> decide
    obtain ⟨mapped, selected⟩ := cmp_branch entry ip .r8 4 forward cmpAt jumpAt failBound
    have tag4 : ip.state.regs.get .r8 = 4 := four
    simp only [if_pos tag4] at mapped selected
    let first := mappedCheck profile+6
    have markAt : At profile first ⟨.mov .w (memory .rdx 18) (.imm 65535), 6⟩ := by cases profile <;> decide +kernel
    have loadAt : At profile (first+6) ip4Load := by cases profile <;> decide +kernel
    have copyAt : At profile (first+6+3) ⟨.mov .d (memory .rdx 20) (.reg .rcx), 3⟩ := by cases profile <;> decide +kernel
    have lenAt : At profile (first+6+3+3) (setLength 28) := by cases profile <;> decide +kernel
    have retAt : At profile (first+6+3+3+5) ⟨.ret, 1⟩ := by cases profile <;> decide +kernel
    obtain ⟨marked, f⟩ := store entry mapped .w (.imm 65535) (.inr ⟨_,rfl⟩) 18 6 rfl (by decide) markAt
    obtain ⟨loaded, l⟩ := load entry marked .rcx .d 16 3 rfl (by decide) loadAt
    obtain ⟨copied, c⟩ := store entry loaded .d (.reg .rcx) (.inl ⟨_,rfl⟩) 20 3 rfl (by decide) copyAt
    obtain ⟨ret, k⟩ := length_reg entry copied 28 lenAt
    have stop := return_step entry ret retAt rfl
    have path := (before.append (ipBranch.append (selected.append (f.append (l.append (c.append
      (k.append stop))))))).finish rfl
    have normalized : Completed profile s.rip (continuation s) s (v6Trace profile s)
        { ret.state with regs := ret.state.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s } := by
      simpa only [v6Trace, if_neg six, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using path
    refine ⟨⟨_, normalized, ret.frame, ?_, rfl, ⟨entry.running,rfl,rfl,?_⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
    · rw [v6Memory, if_neg six]
      have same (old v : Address) : Value.trunc .d (Value.writeView .d old v) = Value.trunc .d v := by
        simp [Value.trunc, Value.writeView, BitVec.and_assoc]
      change (_ : Mem).writeSize .d (output s + 20#64) (Value.trunc .d (Value.writeView .d 0 (s.mem.readSize .d (input s + 16#64)))) = _
      rw [same]
      rfl
    · prove_callee_frame

end Discv5.ShellSockaddr.X86_64
