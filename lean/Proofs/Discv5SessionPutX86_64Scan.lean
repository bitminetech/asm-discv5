import Proofs.Discv5SessionPutX86_64Observers
import X86.Theorems
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem Replay.append {base stop : Address} {s t u : Cpu} {a b : List Access}
    (first : Replay base stop s a t) (last : Replay base stop t b u) : Replay base stop s (a ++ b) u := by
  induction first with
  | done => exact last
  | next live inside fetched rest ih => exact .next live inside fetched (ih last)

theorem scan_marker_load {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (20 : Site)) (away : s.rip ≠ stop) :
    let final := {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64}
    Replay base stop s [⟨s.rip, 4, some (s.regs.r14 + 64#64, 8), none⟩] final := by
  dsimp only
  have op : instructionAt (20 : Site) = ⟨.mov .q (.reg .rax) (.mem (relative .r14 64)), 4⟩ := by decide +kernel
  have fetched := fetch_site base s (20 : Site) loaded here
  rw [op] at fetched
  have effect : step ⟨.mov .q (.reg .rax) (.mem (relative .r14 64)), 4⟩ s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64} := by
    rw [step_mov_reg_mem .q .rax _ live rfl]
    simp [relative, Ea.addr, Ea.offset, Value.writeView_q, Regs.get]
  have seen : observe s ⟨.mov .q (.reg .rax) (.mem (relative .r14 64)), 4⟩ =
      ⟨s.rip, 4, some (s.regs.r14 + 64#64, 8), none⟩ := by
    simp [observe, relative, Ea.addr, Ea.offset, Regs.get]
  rw [← seen, ← effect]
  exact .next live away fetched (.done _)

theorem scan_test_zero (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
    t.flags.zf = (s.regs.rax == 0#64) ∧ t.regs = s.regs ∧ t.mem = s.mem ∧
      t.rip = s.rip + 3#64 ∧ t.ms = none := by
  dsimp only
  rw [step_test_reg_reg .q .rax .rax live]
  simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Cpu.getReg, Regs.get,
    BitVec.and_self, live]

theorem scan_test_branch {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (21 : Site)) (away : s.rip ≠ stop)
    (awayNext : s.rip + 3#64 ≠ stop)
    (targetCanonical : canonical (s.rip + 3#64 + 2#64 + 20#64) = true) :
    let test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    let branch : Instr := ⟨.jcc .e 20, 2⟩
    let mid := step test s
    let final := step branch mid
    Replay base stop s [observe s test, observe mid branch] final ∧
      final.rip = if s.regs.rax == 0#64 then s.rip + 3#64 + 2#64 + 20#64
        else s.rip + 3#64 + 2#64 := by
  dsimp only
  let mid := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
  have facts := scan_test_zero s live
  change mid.flags.zf = _ ∧ mid.regs = _ ∧ mid.mem = _ ∧ mid.rip = _ ∧ mid.ms = _ at facts
  obtain ⟨zero,regs,mem,pc,running⟩ := facts
  have midPc : mid.rip = sitePC base (22 : Site) := by
    rw [pc, here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have opA : instructionAt (21 : Site) = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := by decide +kernel
  have opB : instructionAt (22 : Site) = ⟨.jcc .e 20, 2⟩ := by decide +kernel
  have midAway : mid.rip ≠ stop := by simpa [pc] using awayNext
  have fA := fetch_site base s (21 : Site) loaded here
  have fB := fetch_site base mid (22 : Site) (by simpa [mem] using loaded) midPc
  rw [opA] at fA
  rw [opB] at fB
  constructor
  · exact .next live away fA (.next running midAway fB (.done _))
  · have effect := step_jcc .e 20 running (len := 2) (by intro _; simpa [pc] using targetCanonical)
    change (step ⟨.jcc .e 20, 2⟩ mid).rip = _
    rw [effect]
    simp [Cc.eval, zero, pc]

theorem scan_compare_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩ s =
      {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rcx + 64#64)) s.flags, rip := s.rip + 4#64} := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Cpu.readOperand, relative, Ea.addr, Ea.offset, Regs.get,
    Value.trunc_q]

theorem sub_carry (left right : Address) (flags : Flags) :
    (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

theorem scan_compare_choose (s : Cpu) (live : s.ms = none) :
    let cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩
    let cmov : Instr := ⟨.cmov .b .q .rcx (.reg .r14), 4⟩
    let final := step cmov (step cmp s)
    final.regs.rcx = if s.regs.rax.toNat < (s.mem.readSize .q (s.regs.rcx + 64#64)).toNat
      then s.regs.r14 else s.regs.rcx := by
  dsimp only
  rw [scan_compare_effect s live]
  simp [step, Cpu.stopped, live, Cpu.getReg, Cpu.readOperand, Cpu.setReg, Cpu.setRip, Cc.eval,
    Regs.get, Regs.set, Value.writeView_q, sub_carry]

theorem scan_compare_replay {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (23 : Site)) (away : s.rip ≠ stop)
    (awayNext : s.rip + 4#64 ≠ stop) :
    let cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩
    let cmov : Instr := ⟨.cmov .b .q .rcx (.reg .r14), 4⟩
    let mid := step cmp s
    let final := step cmov mid
    Replay base stop s [observe s cmp, observe mid cmov] final ∧
      final.regs.rcx = if s.regs.rax.toNat < (s.mem.readSize .q (s.regs.rcx + 64#64)).toNat
        then s.regs.r14 else s.regs.rcx := by
  dsimp only
  let mid := step ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩ s
  have effect := scan_compare_effect s live
  change mid = _ at effect
  have midLive : mid.ms = none := by simpa [effect] using live
  have midMem : mid.mem = s.mem := by simp [effect]
  have midPc : mid.rip = sitePC base (24 : Site) := by
    rw [effect, here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have midAway : mid.rip ≠ stop := by simpa [effect] using awayNext
  have opA : instructionAt (23 : Site) = ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩ := by decide +kernel
  have opB : instructionAt (24 : Site) = ⟨.cmov .b .q .rcx (.reg .r14), 4⟩ := by decide +kernel
  have fA := fetch_site base s (23 : Site) loaded here
  have fB := fetch_site base mid (24 : Site) (by simpa [midMem] using loaded) midPc
  rw [opA] at fA
  rw [opB] at fB
  exact ⟨.next live away fA (.next midLive midAway fB (.done _)), scan_compare_choose s live⟩

theorem scan_free_probe {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (20 : Site)) (away : s.rip ≠ stop)
    (awayTest : s.rip + 4#64 ≠ stop) (awayBranch : s.rip + 4#64 + 3#64 ≠ stop)
    (targetCanonical : canonical (s.rip + 4#64 + 3#64 + 2#64 + 20#64) = true) :
    let mid : Cpu := {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64}
    let test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    let branch : Instr := ⟨.jcc .e 20, 2⟩
    let checked := step test mid
    let final := step branch checked
    Replay base stop s ([⟨s.rip, 4, some (s.regs.r14 + 64#64, 8), none⟩] ++
      [observe mid test, observe checked branch]) final ∧
      final.rip = if s.mem.readSize .q (s.regs.r14 + 64#64) == 0#64
        then s.rip + 4#64 + 3#64 + 2#64 + 20#64 else s.rip + 4#64 + 3#64 + 2#64 := by
  dsimp only
  let mid : Cpu := {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64}
  have first := scan_marker_load loaded live here away
  have midPc : mid.rip = sitePC base (21 : Site) := by
    change s.rip + 4#64 = _
    rw [here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have second := scan_test_branch (base := base) (stop := stop) (s := mid)
    (by simpa [mid] using loaded) (by simpa [mid] using live) midPc
    (by simpa [mid] using awayTest) (by simpa [mid] using awayBranch)
    (by simpa [mid] using targetCanonical)
  exact ⟨first.append second.1, by simpa [mid, Regs.set] using second.2⟩

theorem sub_zf (a b : Address) (flags : Flags) : (Flags.sub .q a b flags).zf = (a == b) := by
  change (Value.trunc .q (Value.trunc .q (a - b)) == 0#64) = (a == b)
  simp only [Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (by simpa [h] using (BitVec.sub_add_cancel a b).symm)
  · intro h
    simp [h]

theorem scan_decrement (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.un .dec .q (.reg .rdx), 3⟩ s
    t.regs.rdx = s.regs.rdx - 1#64 ∧ t.regs.r14 = s.regs.r14 ∧ t.flags.zf = (s.regs.rdx == 1#64) ∧
      t.mem = s.mem ∧ t.rip = s.rip + 3#64 ∧ t.ms = none := by
  dsimp only
  rw [step_dec_reg .q .rdx live]
  have z := sub_zf s.regs.rdx 1 s.flags
  simp only [Flags.sub] at z
  simp [Cpu.getReg, Regs.get, Regs.set, Value.writeView_q, Flags.dec, Flags.subResult, Value.trunc_q, live] at *
  exact z

theorem scan_dec_branch {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (26 : Site)) (away : s.rip ≠ stop)
    (awayNext : s.rip + 3#64 ≠ stop)
    (targetCanonical : canonical (s.rip + 3#64 + 2#64 + (-26#64)) = true) :
    let dec : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩
    let branch : Instr := ⟨.jcc .ne (-26), 2⟩
    let mid := step dec s
    let final := step branch mid
    Replay base stop s [observe s dec, observe mid branch] final ∧
      final.regs.rdx = s.regs.rdx - 1#64 ∧ final.regs.r14 = s.regs.r14 ∧
      final.rip = if s.regs.rdx == 1#64 then s.rip + 3#64 + 2#64
        else s.rip + 3#64 + 2#64 + (-26#64) := by
  dsimp only
  let mid := step ⟨.un .dec .q (.reg .rdx), 3⟩ s
  have facts := scan_decrement s live
  change mid.regs.rdx = _ ∧ mid.regs.r14 = _ ∧ mid.flags.zf = _ ∧ mid.mem = _ ∧ mid.rip = _ ∧ mid.ms = _ at facts
  obtain ⟨count, slot, zero, mem, pc, running⟩ := facts
  have midPc : mid.rip = sitePC base (27 : Site) := by
    rw [pc, here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have midAway : mid.rip ≠ stop := by simpa [pc] using awayNext
  have opA : instructionAt (26 : Site) = ⟨.un .dec .q (.reg .rdx), 3⟩ := by decide +kernel
  have opB : instructionAt (27 : Site) = ⟨.jcc .ne (-26), 2⟩ := by decide +kernel
  have fA := fetch_site base s (26 : Site) loaded here
  have fB := fetch_site base mid (27 : Site) (by simpa [mem] using loaded) midPc
  rw [opA] at fA
  rw [opB] at fB
  constructor
  · exact .next live away fA (.next running midAway fB (.done _))
  · have effect := step_jcc .ne (-26) running (len := 2) (by intro _; simpa [pc] using targetCanonical)
    change (step ⟨.jcc .ne (-26), 2⟩ mid).regs.rdx = _ ∧ (step ⟨.jcc .ne (-26), 2⟩ mid).regs.r14 = _ ∧ (step ⟨.jcc .ne (-26), 2⟩ mid).rip = _
    rw [effect]
    simp [Cc.eval, zero, pc, count, slot]

theorem scan_advance_one {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (25 : Site)) (away : s.rip ≠ stop) :
    let op : Instr := ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩
    let t := step op s
    Replay base stop s [observe s op] t ∧
      t.regs.r14 = s.regs.r14 + 112#64 ∧ t.regs.rdx = s.regs.rdx ∧
      t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.ms = none := by
  dsimp only
  have code : instructionAt (25 : Site) = ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩ := by decide +kernel
  have fetched := fetch_site base s (25 : Site) loaded here
  rw [code] at fetched
  constructor
  · exact .next live away fetched (.done _)
  · rw [Discv5.Bucket.X86_64.immediate_add s .r14 112 4 live]
    simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, live]

theorem scan_advance {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (25 : Site)) (away : s.rip ≠ stop)
    (awayDec : s.rip + 4#64 ≠ stop) (awayBranch : s.rip + 4#64 + 3#64 ≠ stop)
    (targetCanonical : canonical (s.rip + 4#64 + 3#64 + 2#64 + (-26#64)) = true) :
    let add : Instr := ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩
    let dec : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩
    let branch : Instr := ⟨.jcc .ne (-26), 2⟩
    let mid := step add s
    let checked := step dec mid
    let final := step branch checked
    Replay base stop s ([observe s add] ++ [observe mid dec, observe checked branch]) final ∧
      final.regs.r14 = s.regs.r14 + 112#64 ∧ final.regs.rdx = s.regs.rdx - 1#64 ∧
      final.rip = if s.regs.rdx == 1#64 then s.rip + 4#64 + 3#64 + 2#64
        else s.rip + 4#64 + 3#64 + 2#64 + (-26#64) := by
  dsimp only
  let mid := step ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩ s
  have first := scan_advance_one loaded live here away
  have slot := first.2.1
  have count := first.2.2.1
  have memory := first.2.2.2.1
  have pc := first.2.2.2.2.1
  have running := first.2.2.2.2.2
  change mid.regs.r14 = _ at slot
  change mid.regs.rdx = _ at count
  change mid.mem = _ at memory
  change mid.rip = _ at pc
  change mid.ms = _ at running
  have midPc : mid.rip = sitePC base (26 : Site) := by
    rw [pc, here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have second := scan_dec_branch (base := base) (stop := stop) (s := mid)
    (by simpa [memory] using loaded) running midPc (by simpa [pc] using awayDec)
    (by simpa [pc] using awayBranch) (by simpa [pc] using targetCanonical)
  have secondFacts := second.2
  rw [slot, count, pc] at secondFacts
  exact ⟨first.1.append second.1, secondFacts.2.1, secondFacts.1, secondFacts.2.2⟩

theorem scan_compare_frame (s : Cpu) (live : s.ms = none) :
    let cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩
    let cmov : Instr := ⟨.cmov .b .q .rcx (.reg .r14), 4⟩
    let final := step cmov (step cmp s)
    final.regs = s.regs.set .rcx (if s.regs.rax.toNat < (s.mem.readSize .q (s.regs.rcx + 64#64)).toNat
      then s.regs.r14 else s.regs.rcx) ∧ final.mem = s.mem ∧ final.ms = none ∧
      final.rip = s.rip + 4#64 + 4#64 := by
  dsimp only
  rw [scan_compare_effect s live]
  simp [step, Cpu.stopped, live, Cpu.getReg, Cpu.readOperand, Cpu.setReg, Cpu.setRip,
    Cc.eval, Regs.get, Value.writeView_q, sub_carry]

theorem scan_test_branch_frame (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.rip + 3#64 + 2#64 + 20#64) = true) :
    let test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    let branch : Instr := ⟨.jcc .e 20, 2⟩
    let final := step branch (step test s)
    final.regs = s.regs ∧ final.mem = s.mem ∧ final.ms = none := by
  dsimp only
  let mid := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
  have facts := scan_test_zero s live
  change mid.flags.zf = _ ∧ mid.regs = _ ∧ mid.mem = _ ∧ mid.rip = _ ∧ mid.ms = _ at facts
  obtain ⟨_,regs,mem,pc,running⟩ := facts
  have effect := step_jcc .e 20 running (len := 2) (by intro _; simpa [pc] using targetCanonical)
  change (step ⟨.jcc .e 20, 2⟩ mid).regs = _ ∧ (step ⟨.jcc .e 20, 2⟩ mid).mem = _ ∧
    (step ⟨.jcc .e 20, 2⟩ mid).ms = _
  rw [effect]
  simp [regs, mem, running]

theorem scan_decrement_regs (s : Cpu) (live : s.ms = none) :
    (step ⟨.un .dec .q (.reg .rdx), 3⟩ s).regs = s.regs.set .rdx (s.regs.rdx - 1#64) := by
  rw [step_dec_reg .q .rdx live]
  simp [Cpu.getReg, Regs.get, Value.writeView_q, Flags.subResult, Value.trunc_q]

theorem scan_advance_frame (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.rip + 4#64 + 3#64 + 2#64 + (-26#64)) = true) :
    let add : Instr := ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩
    let dec : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩
    let branch : Instr := ⟨.jcc .ne (-26), 2⟩
    let final := step branch (step dec (step add s))
    final.regs = (s.regs.set .r14 (s.regs.r14 + 112#64)).set .rdx (s.regs.rdx - 1#64) ∧
      final.mem = s.mem ∧ final.ms = none := by
  dsimp only
  let mid := step ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩ s
  have addEffect := Discv5.Bucket.X86_64.immediate_add s .r14 112 4 live
  change mid = _ at addEffect
  have mr : mid.regs = s.regs.set .r14 (s.regs.r14 + 112#64) := by
    simp [addEffect, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView_q]
  have mm : mid.mem = s.mem := by simp [addEffect, Cpu.setFlags, Cpu.setReg, Cpu.setRip]
  have mp : mid.rip = s.rip + 4#64 := by simp [addEffect, Cpu.setFlags, Cpu.setReg, Cpu.setRip]
  have ml : mid.ms = none := by simpa [addEffect, Cpu.setFlags, Cpu.setReg, Cpu.setRip] using live
  let dec := step ⟨.un .dec .q (.reg .rdx), 3⟩ mid
  have facts := scan_decrement mid ml
  change dec.regs.rdx = _ ∧ dec.regs.r14 = _ ∧ dec.flags.zf = _ ∧ dec.mem = _ ∧ dec.rip = _ ∧ dec.ms = _ at facts
  obtain ⟨_,_,_,dm,dp,dl⟩ := facts
  have dr := scan_decrement_regs mid ml
  change dec.regs = _ at dr
  have effect := step_jcc .ne (-26) dl (len := 2) (by intro _; simpa [dp, mp] using targetCanonical)
  change (step ⟨.jcc .ne (-26), 2⟩ dec).regs = _ ∧ (step ⟨.jcc .ne (-26), 2⟩ dec).mem = _ ∧
    (step ⟨.jcc .ne (-26), 2⟩ dec).ms = _
  rw [effect]
  simp [dr, mr, Regs.set, dm, mm, dl]

theorem scan_free_probe_frame (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.rip + 4#64 + 3#64 + 2#64 + 20#64) = true) :
    let load : Instr := ⟨.mov .q (.reg .rax) (.mem (relative .r14 64)), 4⟩
    let test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    let branch : Instr := ⟨.jcc .e 20, 2⟩
    let final := step branch (step test (step load s))
    final.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)) ∧
      final.mem = s.mem ∧ final.ms = none := by
  dsimp only
  let mid := step ⟨.mov .q (.reg .rax) (.mem (relative .r14 64)), 4⟩ s
  have effect : mid = {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64} := by
    dsimp only [mid]
    rw [step_mov_reg_mem .q .rax _ live rfl]
    simp [relative, Ea.addr, Ea.offset, Value.writeView_q, Regs.get]
  have result := scan_test_branch_frame mid (by simpa [effect] using live)
    (by simpa [effect] using targetCanonical)
  change (step ⟨.jcc .e 20, 2⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ mid)).regs = _ ∧
    (step ⟨.jcc .e 20, 2⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ mid)).mem = _ ∧
    (step ⟨.jcc .e 20, 2⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ mid)).ms = _
  simpa [effect] using result

theorem scan_exit_target (base : Address) :
    sitePC base (20 : Site) + 4#64 + 3#64 + 2#64 + 20#64 = sitePC base (29 : Site) := by
  simp only [sitePC, offsets, BitVec.add_assoc]
  rfl

theorem scan_repeat_target (base : Address) :
    sitePC base (25 : Site) + 4#64 + 3#64 + 2#64 + (-26#64) = sitePC base (20 : Site) := by
  simp only [sitePC, offsets, BitVec.add_assoc]
  rfl

theorem scan_occupied_target (base : Address) :
    sitePC base (20 : Site) + 4#64 + 3#64 + 2#64 = sitePC base (23 : Site) := by
  simp only [sitePC, offsets, BitVec.add_assoc]
  rfl

theorem scan_after_compare (base : Address) :
    sitePC base (23 : Site) + 4#64 + 4#64 = sitePC base (25 : Site) := by
  simp only [sitePC, offsets, BitVec.add_assoc]
  rfl

end Discv5.SessionPut.X86_64
