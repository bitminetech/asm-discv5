import Proofs.Discv5ShellOpenARM64MacOSInvoke

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

theorem Path.next (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot) (instr : Instr)
    (encoding : decoded i = some instr) (ordinary : instr ≠ .system false 0)
    (evaluated : (userProgram s.pc).evalInst instr u = z)
    (mem : z.mem = u.mem) (state : z.status = u.status) (sp : z.sp = u.sp)
    (a : z.readReg64 (.gpr 19) = u.readReg64 (.gpr 19))
    (b : z.readReg64 (.gpr 20) = u.readReg64 (.gpr 20))
    (d : z.readReg64 (.gpr 21) = u.readReg64 (.gpr 21))
    (pos : z.pc = u.pc + 4#64) (adjacent : i.val * 4 + 4 = j.val * 4)
    (loan : UserLoan s u instr := by trivial)
    (located : Located (layout s) u instr := by trivial)
    (linear : targetPC (layout s) c.replies i u.pc instr = u.pc + 4 := by rfl) : Path s c t z v j (n + 1) effects :=
  p.extend e encoding ordinary evaluated (p.work.same mem (state.trans p.work.running) sp a b d)
    (by rw [pos, p.pc]; exact pc_step adjacent) loan located (pos.trans linear.symm)

theorem tag_value (e : Entry ep s) (stable : Frame s u) :
    u.mem.read64 ((input s).base + 8#64) = (family ep).toBitVec := by
  have initial : s.mem.read64 ((input s).base + 8#64) = (family ep).toBitVec := by
    have typed := e.encoded
    cases ep <;> exact typed.2.1
  rw [← initial]
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j hj
  exact frame_immutable e stable (r := input s) (by simp)
    (offset_span (e.regions (input s) (by simp [readableRegions, protectedData])) (off := 8) (width := 8)
      (of_decide_eq_true rfl) j hj)

theorem load_tag (p : Path s c t u v 20 n effects) (e : Entry ep s) :
    Path s c t ((u.writeReg64 (.gpr 9) (family ep).toBitVec).advancePC) v 21 (n + 1) effects := by
  have loan : ReadLoan s u (u.readReg64 (.gpr 19) + 8#64) 8 := by
    rw [p.work.inputAddr]
    exact read_loan e p.work.frame (r := input s) (by simp [readableRegions, protectedData])
      (off := 8) (width := 8) (of_decide_eq_true rfl)
  have step := Discv5.ShellSockaddr.ARM64.eval_load64 .macos s.pc u 9 19 8#64 loan.2
  rw [p.work.inputAddr, tag_value e p.work.frame] at step
  exact p.next e 21 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8))
    (by decide +kernel) (by decide) step rfl rfl rfl rfl rfl rfl rfl (by decide) loan
    (congrArg (· + 8#64) p.work.inputAddr)

def initial (ep : UDPEndpoint) : Surface
  | .fd => -1
  | .tag => (family ep).toBitVec
  | .size => 56
  | .kind => 6
  | _ => 0

set_option maxHeartbeats 3000000 in
theorem header (p : Path s c t u v 10 n effects) (e : Entry ep s) :
    ∃ r, Path s c t r (put (put (put v .size 56) .kind 6) .error 0) 15 (n + 5) effects ∧ r.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  have a := p.next (z := (u.writeReg64 (.gpr 9) 56).advancePC)
    e 11 (.moveWide .W64 .MOVZ (.gpr 9) 56 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have b := a.store e 12 .size 56 (.gpr 9) 21 0 (by decide +kernel) rfl
    (by rw [a.work.eventAddr]; rfl) (by decide)
  have d := b.next (z := ((storeCell s _ .size 56).writeReg64 (.gpr 9) 6).advancePC)
    e 13 (.moveWide .W64 .MOVZ (.gpr 9) 6 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have f := d.store e 14 .kind 6 (.gpr 9) 21 8 (by decide +kernel) rfl
    (by rw [d.work.eventAddr]; rfl) (by decide)
  have g := f.store e 15 .error 0 .xzr 21 16 (by decide +kernel) rfl
    (by rw [f.work.eventAddr]; rfl) (by decide)
  exact ⟨_, g, rfl⟩

def cleared (v : Surface) := put (put (put (put v .port 0) .family 0) .low 0) .high 0

theorem clearEndpoint (p : Path s c t u v 15 n effects) (e : Entry ep s) :
    ∃ r, Path s c t r (cleared v) 18 (n + 3) effects ∧ r.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  have add := Discv5.Bucket.ARM64.add_imm s.pc u (.gpr 9) (.gpr 21) 24
  have a := p.next (z := (u.writeReg64 (.gpr 9) (u.readReg64 (.gpr 21) + 24#64)).advancePC)
    e 16 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 21) 24 false) (by decide +kernel) (by decide)
    add rfl rfl rfl rfl rfl rfl rfl (by decide)
  have b := a.clear e 17 .port .family 0 (by decide +kernel)
    (by change u.readReg64 (.gpr 21) + 24#64 + 0#64 = _
        rw [p.work.eventAddr, BitVec.add_zero]; rfl)
    (by unfold Cell.addr; rw [BitVec.add_assoc]; rfl) (of_decide_eq_true rfl) (by decide)
    (by change (eventStorage s).base + 24#64 + _ = _; rw [BitVec.add_assoc]; rfl)
  have d := b.clear e 18 .low .high 16 (by decide +kernel)
    (by change u.readReg64 (.gpr 21) + 24#64 + 16#64 = _
        rw [p.work.eventAddr, BitVec.add_assoc]; rfl)
    (by unfold Cell.addr; rw [BitVec.add_assoc]; rfl) (of_decide_eq_true rfl) (by decide)
    (by change (eventStorage s).base + 24#64 + _ = _; rw [BitVec.add_assoc]; rfl)
  exact ⟨_, d, rfl⟩

theorem prepare (p : Path s c t u v 10 n effects) (e : Entry ep s) :
    ∃ r, Path s c t r (initial ep) 22 (n + 12) effects ∧ r.readReg64 (.gpr 9) = (family ep).toBitVec ∧
      r.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  obtain ⟨_, a, tls₁⟩ := header p e
  obtain ⟨mid, b, tls₂⟩ := clearEndpoint a e
  have d := b.next (z := (mid.writeReg64 (.gpr 22) (-1)).advancePC)
    e 19 (.moveWide .W64 .MOVN (.gpr 22) 0 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have f := d.store e 20 .fd (-1) (.gpr 22) 20 0 (by decide +kernel) rfl
    (by rw [d.work.contextAddr]; rfl) (by decide)
  have g := load_tag f e
  have k := g.store e 22 .tag (family ep).toBitVec (.gpr 9) 20 8 (by decide +kernel) rfl
    (by rw [g.work.contextAddr]; rfl) (by decide)
  have same : put (put (cleared (put (put (put v .size 56) .kind 6) .error 0)) .fd (-1))
      .tag (family ep).toBitVec = initial ep := by funext cell; cases cell <;> rfl
  rw [same] at k
  exact ⟨_, k, rfl, tls₂.trans tls₁⟩

end Discv5.ShellOpen.ARM64.MacOS
