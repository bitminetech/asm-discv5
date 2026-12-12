import ImportedProofs.Discv5PacketDecode.X86_64.AuthDispatchInit

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)

def authTest (reg : GPR) (word : Val) (skip : Val) (width : Nat) : List Instr :=
  [compareWord (.reg reg) (.imm word) 4, ⟨.jcc .ne skip, width⟩]

def authTestEvents (p : Program) (site : Nat) (reg : GPR) (word skip : Val) (width : Nat) : List Event :=
  [(p.wrapper + BitVec.ofNat 64 site, compareWord (.reg reg) (.imm word) 4, []),
   (p.wrapper + BitVec.ofNat 64 (site + 4), ⟨.jcc .ne skip, width⟩, [])]

theorem not_equal_decision (left right : Val) (flags : Flags) :
    Cc.ne.eval (Flags.sub .q left right flags) = !(left == right) := by
  change Bool.not (Cc.e.eval (Flags.sub .q left right flags)) = _
  rw [equal_decision]

set_option maxRecDepth 12000 in
theorem Entry.auth_test {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (site jump width : Nat) (reg : GPR) (word skip : Val)
    (pc : s.rip = p.wrapper + BitVec.ofNat 64 site) (live : s.ms = none) (images : Images p s)
    (first : ReadyStep p initial packet.size site (compareWord (.reg reg) (.imm word) 4) s)
    (second : ReadyStep p initial packet.size (site + 4) ⟨.jcc .ne skip, width⟩
      (step (compareWord (.reg reg) (.imm word) 4) s))
    (edge : BitVec.ofNat 64 (site + 4 + width) + skip = BitVec.ofNat 64 jump)
    (valid : canonical (p.wrapper + BitVec.ofNat 64 jump) = true) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authTest reg word skip width) s) ∧
      trace = authTestEvents p site reg word skip width ∧
      let out := runLinear (authTest reg word skip width) s
      out.rip = p.wrapper + BitVec.ofNat 64 (if s.regs.get reg = word then site + 4 + width else jump) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  let cmp := compareWord (.reg reg) (.imm word) 4
  let tested := step cmp s
  have effect := cmp_immediate_state s live reg word 4
  change tested = _ at effect
  have path : ReadyPath p initial packet.size [(site, cmp), (site + 4, ⟨.jcc .ne skip, width⟩)] s :=
    ⟨first, second, trivial⟩
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  have fallthrough : tested.rip + BitVec.ofNat 64 width =
      p.wrapper + BitVec.ofNat 64 (site + 4 + width) := by
    rw [effect, pc, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
  have target : tested.rip + BitVec.ofNat 64 width + skip = p.wrapper + BitVec.ofNat 64 jump := by
    rw [fallthrough, BitVec.add_assoc, edge]
  have action := step_jcc (s := tested) (len := width) .ne skip
    (by rw [effect]; exact live) (fun _ => by rw [target]; exact valid)
  have exactTrace : trace = authTestEvents p site reg word skip width := by
    have testedPC : tested.rip = p.wrapper + BitVec.ofNat 64 (site + 4) := second.pc
    have seen1 : localAccesses s cmp = some [] := rfl
    have seen2 : localAccesses tested ⟨.jcc .ne skip, width⟩ = some [] := rfl
    rw [ran.events_eq]
    change [(s.rip, cmp, (localAccesses s cmp).getD []),
      (tested.rip, _, (localAccesses tested _).getD [])] = _
    rw [pc, testedPC, seen1, seen2]
    rfl
  refine ⟨trace, ran.replay, exactTrace, ?_⟩
  rw [show runLinear (authTest reg word skip width) s = step ⟨.jcc .ne skip, width⟩ tested from rfl]
  rw [action, target, fallthrough, effect, not_equal_decision]
  by_cases eq : s.regs.get reg = word <;> simp [eq, live]

set_option maxRecDepth 12000 in
theorem Entry.message_flag_test {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 487#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authTest .rax 0 33 2) s) ∧
      trace = authTestEvents p 487 .rax 0 33 2 ∧
      let out := runLinear (authTest .rax 0 33 2) s
      out.rip = (if s.regs.get .rax = 0#64 then p.wrapper + 493#64 else p.wrapper + 526#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have tested := cmp_immediate_state s live .rax (0#64) 4
  obtain ⟨trace, ran, exactEvents, next, rest⟩ := entry.auth_test 487 526 2 .rax (0#64) 33 pc live images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [tested, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [tested]; exact live) rfl) (by decide) (entry.code_at (offset := 526) (by decide)).1
  refine ⟨trace, ran, exactEvents, ?_, rest⟩
  by_cases seen : s.regs.get .rax = 0#64 <;> simpa only [seen, if_true, if_false] using next

set_option maxRecDepth 12000 in
theorem Entry.message_length_test {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 493#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authTest .rcx 32 233 6) s) ∧
      trace = authTestEvents p 493 .rcx 32 233 6 ∧
      let out := runLinear (authTest .rcx 32 233 6) s
      out.rip = (if s.regs.get .rcx = 32#64 then p.wrapper + 503#64 else p.wrapper + 736#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have tested := cmp_immediate_state s live .rcx (32#64) 4
  obtain ⟨trace, ran, exactEvents, next, rest⟩ := entry.auth_test 493 736 6 .rcx (32#64) 233 pc live images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [tested, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [tested]; exact live) rfl) (by decide) (entry.code_at (offset := 736) (by decide)).1
  refine ⟨trace, ran, exactEvents, ?_, rest⟩
  by_cases seen : s.regs.get .rcx = 32#64 <;> simpa only [seen, if_true, if_false] using next

set_option maxRecDepth 12000 in
theorem Entry.challenge_flag_test {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 526#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authTest .rax 1 52 2) s) ∧
      trace = authTestEvents p 526 .rax 1 52 2 ∧
      let out := runLinear (authTest .rax 1 52 2) s
      out.rip = (if s.regs.get .rax = 1#64 then p.wrapper + 532#64 else p.wrapper + 584#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have tested := cmp_immediate_state s live .rax (1#64) 4
  obtain ⟨trace, ran, exactEvents, next, rest⟩ := entry.auth_test 526 584 2 .rax (1#64) 52 pc live images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [tested, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [tested]; exact live) rfl) (by decide) (entry.code_at (offset := 584) (by decide)).1
  refine ⟨trace, ran, exactEvents, ?_, rest⟩
  by_cases seen : s.regs.get .rax = 1#64 <;> simpa only [seen, if_true, if_false] using next

set_option maxRecDepth 12000 in
theorem Entry.challenge_length_test {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 532#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authTest .rcx 24 194 6) s) ∧
      trace = authTestEvents p 532 .rcx 24 194 6 ∧
      let out := runLinear (authTest .rcx 24 194 6) s
      out.rip = (if s.regs.get .rcx = 24#64 then p.wrapper + 542#64 else p.wrapper + 736#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have tested := cmp_immediate_state s live .rcx (24#64) 4
  obtain ⟨trace, ran, exactEvents, next, rest⟩ := entry.auth_test 532 736 6 .rcx (24#64) 194 pc live images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [tested, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [tested]; exact live) rfl) (by decide) (entry.code_at (offset := 736) (by decide)).1
  refine ⟨trace, ran, exactEvents, ?_, rest⟩
  by_cases seen : s.regs.get .rcx = 24#64 <;> simpa only [seen, if_true, if_false] using next

set_option maxRecDepth 12000 in
theorem Entry.handshake_flag_test {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 584#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authTest .rax 2 142 6) s) ∧
      trace = authTestEvents p 584 .rax 2 142 6 ∧
      let out := runLinear (authTest .rax 2 142 6) s
      out.rip = (if s.regs.get .rax = 2#64 then p.wrapper + 594#64 else p.wrapper + 736#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have tested := cmp_immediate_state s live .rax (2#64) 4
  obtain ⟨trace, ran, exactEvents, next, rest⟩ := entry.auth_test 584 736 6 .rax (2#64) 142 pc live images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [tested, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [tested]; exact live) rfl) (by decide) (entry.code_at (offset := 736) (by decide)).1
  refine ⟨trace, ran, exactEvents, ?_, rest⟩
  by_cases seen : s.regs.get .rax = 2#64 <;> simpa only [seen, if_true, if_false] using next

def authDispatchOffset (flag count : Val) : Val :=
  if flag = 0#64 then if count = 32#64 then 503#64 else 736#64
  else if flag = 1#64 then if count = 24#64 then 542#64 else 736#64
  else if flag = 2#64 then 594#64 else 736#64

def authDispatchEvents (p : Program) (flag : Val) : List Event :=
  authTestEvents p 487 .rax 0 33 2 ++
    if flag = 0#64 then authTestEvents p 493 .rcx 32 233 6
    else authTestEvents p 526 .rax 1 52 2 ++
      if flag = 1#64 then authTestEvents p 532 .rcx 24 194 6
      else authTestEvents p 584 .rax 2 142 6

theorem Entry.auth_dispatch {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 487#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = authDispatchEvents p (s.regs.get .rax) ∧
      out.rip = p.wrapper + authDispatchOffset (s.regs.get .rax) (s.regs.get .rcx) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  let msg := runLinear (authTest .rax 0 33 2) s
  obtain ⟨trace, tested, messageEvents, next, mem, regs, running⟩ := entry.message_flag_test pc live images
  by_cases isMsg : s.regs.get .rax = 0#64
  · have atCount : msg.rip = p.wrapper + 493#64 := next.trans (if_pos isMsg)
    obtain ⟨more, checked, lengthEvents, target, countMem, countRegs, countLive⟩ :=
      entry.message_length_test atCount running (entry.replay_images images tested)
    rw [show msg.regs.get .rcx = s.regs.get .rcx by rw [show msg.regs = s.regs from regs]] at target
    refine ⟨trace ++ more, _, tested.append checked, by rw [authDispatchEvents, if_pos isMsg, messageEvents, lengthEvents],
      ?_, countMem.trans mem, countRegs.trans regs, countLive⟩
    unfold authDispatchOffset
    rw [if_pos isMsg]
    by_cases width : s.regs.get .rcx = 32#64 <;> simp only [width, if_true, if_false] at target ⊢ <;> exact target
  · have atChallenge : msg.rip = p.wrapper + 526#64 := next.trans (if_neg isMsg)
    let challenge := runLinear (authTest .rax 1 52 2) msg
    obtain ⟨more, testedChallenge, challengeEvents, nextChallenge, challengeMem, challengeRegs, challengeLive⟩ :=
      entry.challenge_flag_test atChallenge running (entry.replay_images images tested)
    have all := tested.append testedChallenge
    rw [show msg.regs.get .rax = s.regs.get .rax by rw [show msg.regs = s.regs from regs]] at nextChallenge
    by_cases isChallenge : s.regs.get .rax = 1#64
    · have atCount : challenge.rip = p.wrapper + 532#64 := nextChallenge.trans (if_pos isChallenge)
      obtain ⟨last, checked, lengthEvents, target, countMem, countRegs, countLive⟩ :=
        entry.challenge_length_test atCount challengeLive (entry.replay_images images all)
      rw [show challenge.regs.get .rcx = s.regs.get .rcx by rw [show challenge.regs = s.regs from challengeRegs.trans regs]] at target
      refine ⟨(trace ++ more) ++ last, _, all.append checked,
        by rw [authDispatchEvents, if_neg isMsg, if_pos isChallenge, messageEvents, challengeEvents, lengthEvents, List.append_assoc],
        ?_, countMem.trans (challengeMem.trans mem),
        countRegs.trans (challengeRegs.trans regs), countLive⟩
      unfold authDispatchOffset
      rw [if_neg isMsg, if_pos isChallenge]
      by_cases width : s.regs.get .rcx = 24#64 <;> simp only [width, if_true, if_false] at target ⊢ <;> exact target
    · have atHandshake : challenge.rip = p.wrapper + 584#64 := nextChallenge.trans (if_neg isChallenge)
      obtain ⟨last, checked, handshakeEvents, target, endMem, endRegs, endLive⟩ :=
        entry.handshake_flag_test atHandshake challengeLive (entry.replay_images images all)
      rw [show challenge.regs.get .rax = s.regs.get .rax by rw [show challenge.regs = s.regs from challengeRegs.trans regs]] at target
      refine ⟨(trace ++ more) ++ last, _, all.append checked,
        by rw [authDispatchEvents, if_neg isMsg, if_neg isChallenge, messageEvents, challengeEvents, handshakeEvents, List.append_assoc],
        ?_, endMem.trans (challengeMem.trans mem),
        endRegs.trans (challengeRegs.trans regs), endLive⟩
      unfold authDispatchOffset
      rw [if_neg isMsg, if_neg isChallenge]
      by_cases kind : s.regs.get .rax = 2#64 <;> simp only [kind, if_true, if_false] at target ⊢ <;> exact target

end Discv5.PacketDecode.X86_64
