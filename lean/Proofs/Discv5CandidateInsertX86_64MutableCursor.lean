import Proofs.Discv5CandidateInsertX86_64MutableFrame

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (immediate_add immediate_sub)
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure MutableCursor (initial : Cpu) (i : Site) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip i
  live : s.ms = none
  frame : MutableFrame initial s.mem
  stable : ambient s = ambient initial

theorem MutableCursor.ofCursor {initial s : Cpu} {i : Site} (cursor : Cursor initial i s) :
    MutableCursor initial i s := ⟨cursor.pc, cursor.live, MutableFrame.ofStack cursor.frame, cursor.stable⟩

theorem MutableCursor.instruction {a : Authority} {initial s t : Cpu} {i : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (effect : step (instructionAt i) s = t)
    (observation : observe s (instructionAt i) = e) :
    Replay initial.rip (continuation initial) s [e] t := by
  have replay := retireAt entry i (start.frame.caller entry) start.live start.pc effect
  rwa [observation] at replay

theorem MutableCursor.scalar {a : Authority} {initial s t : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (effect : step (instructionAt i) s = t)
    (here : t.rip = sitePC initial.rip j) (memory : t.mem = s.mem) (stays : ambient t = ambient s)
    (observation : observe s (instructionAt i) = e) :
    Replay initial.rip (continuation initial) s [e] t ∧ MutableCursor initial j t :=
  ⟨start.instruction entry effect observation, here, (congrArg Cpu.ms stays).trans start.live,
    memory.symm ▸ start.frame, stays.trans start.stable⟩


theorem MutableCursor.moveAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ MutableCursor initial j t := by
  refine start.scalar (j := j) (t := movePC s dst (s.regs.get src) (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · rw [op, step_mov_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc


theorem MutableCursor.immAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (Value.trunc .d value) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ MutableCursor initial j t := by
  refine start.scalar (j := j) (t := movePC s dst (Value.trunc .d value) (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · rw [op, step_mov_reg_imm .d dst value start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc


theorem MutableCursor.arithmeticAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (kind : BinKind) (allowed : kind = .add ∨ kind = .sub)
    (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin kind .q (.reg dst) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := arithmetic s kind dst value (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ MutableCursor initial j t := by
  rcases allowed with rfl | rfl
  all_goals
    refine start.scalar (j := j) entry ?_ ?_ ?_ ?_ ?_
    · first
      | rw [op, immediate_add _ _ _ _ start.live, start.pc, site_add _ i j _ next]
      | rw [op, immediate_sub _ _ _ _ start.live, start.pc, site_add _ i j _ next]
      simp [arithmetic, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView_q]
    · rfl
    · rfl
    · rfl
    · unfold event
      rw [op]
      exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

theorem MutableCursor.branchAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (cc : Cc) (disp : Address) (taken : Bool)
    (op : instructionAt i = ⟨.jcc cc disp, 2⟩) (test : cc.eval s.flags = taken)
    (next : BitVec.ofNat 64 offsets[i.val]! + 2#64 + (if taken then disp else 0#64) =
      BitVec.ofNat 64 offsets[j.val]!) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ MutableCursor initial j t := by
  refine start.scalar (j := j) (t := s.setRip (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · have allowed (h : cc.eval s.flags = true) :
        canonical (s.rip + BitVec.ofNat 64 2 + disp) = true := by
      have yes := test.symm.trans h
      have edge := site_add initial.rip i j (2#64 + disp) (by simpa [yes, BitVec.add_assoc] using next)
      rw [start.pc, BitVec.add_assoc, edge]
      exact site_canonical entry j
    rw [op, step_jcc cc disp start.live allowed, test]
    cases taken
    · change s.setRip (s.rip + 2#64) = _
      rw [start.pc, site_add _ i j 2#64 (by simpa using next)]
    · change s.setRip (s.rip + 2#64 + disp) = _
      rw [start.pc, BitVec.add_assoc, site_add _ i j (2#64 + disp) (by simpa [BitVec.add_assoc] using next)]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.pc


theorem MutableCursor.jumpAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), 2⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (2#64 + disp) = BitVec.ofNat 64 offsets[j.val]!) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ MutableCursor initial j t := by
  refine start.scalar (j := j) (t := s.setRip (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · have eq : s.rip + BitVec.ofNat 64 2 + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op, step_jmp_rel disp start.live (by rw [eq]; exact site_canonical entry j), eq]
    rfl
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.pc

theorem Effect.atMutableSite {a : Authority} {initial s t : Cpu} {i j : Site} {r : Regs} {p : Address}
    (entry : Entry a initial) (start : MutableCursor initial i s) (e : Effect s t r p)
    (native : retire i s = t) (to : p = sitePC initial.rip j)
    (observation : observe s (instructionAt i) = observed) :
    Replay initial.rip (continuation initial) s [observed] t ∧ MutableCursor initial j t :=
  start.scalar entry native (e.pc.trans to) e.mem e.ambientEq observation

end Discv5.CandidateInsert.X86_64
