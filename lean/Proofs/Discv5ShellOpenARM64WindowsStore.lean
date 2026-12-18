import Proofs.Discv5ShellOpenARM64WindowsSurface

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows (Receipt)
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v v' : Surface} {c : Environment}

structure Path (s : State) (c : Environment) (t u : State) (v : Surface) (i : Slot)
    (bound : Nat) (effects : List Receipt := []) (last : Option UInt32 := none) : Prop where
  work : Working s u v
  pc : u.pc = pcAt s.pc i
  run : ∃ trace, Directed s c t trace effects u none last ∧ trace.length ≤ bound

theorem Path.append {i j : Slot} {n m : Nat} {before after : List Receipt}
    (left : Path s c t u v i n before) (right : Path s c u z v' j m after) :
    Path s c t z v' j (n + m) (before ++ after) := by
  obtain ⟨_, r, hr⟩ := left.run
  obtain ⟨_, q, hq⟩ := right.run
  exact ⟨right.work, right.pc, _, r.append q, by rw [List.length_append]; omega⟩

theorem Path.beginAt (w : Working s t v) {i : Slot} (pos : t.pc = pcAt s.pc i) :
    Path s c t t v i 0 := ⟨w, pos, [], .done _, Nat.zero_le _⟩

theorem Path.extend {last : Option UInt32} {i j : Slot} {n : Nat} {effects : List Receipt}
    (p : Path s c t u v i n effects last) (e : Entry ep s) {instr : Instr}
    (encoding : decoded i = some instr) (ordinary : instr ≠ .system false 0)
    (evaluated : (userProgram s.pc).evalInst instr u = z) (w : Working s z v')
    (pc : z.pc = pcAt s.pc j) (loan : UserLoan s u instr := by trivial)
    (located : Located (layout s) u instr := by trivial)
    (progress : z.pc = targetPC (layout s) c.replies i u.pc instr := by rfl) :
    Path s c t z v' j (n + 1) effects last := by
  obtain ⟨trace, prior, len⟩ := p.run
  have one : Directed s c u [observe i instr u] [] z last last :=
    .ordinary i instr (fetches e p.work.frame p.pc p.work.running encoding)
      (caller_live e p.pc) ordinary loan located progress evaluated (.done _)
  refine ⟨w, pc, trace ++ [observe i instr u], ?_, ?_⟩
  · simpa only [List.append_nil] using prior.append one
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

def storeCell (s u : State) (cell : Cell) (x : Address) : State :=
  (u.setMem (u.mem.write64 (cell.addr s) x)).advancePC

theorem Path.store {i : Slot} {n : Nat} {effects : List Receipt}
    (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (cell : Cell) (x : Address) (src : Reg) (ptr : BitVec 5) (off : Address)
    (encoding : decoded i = some (.str .X64 src (.Offset (.gpr ptr) off)))
    (value : u.readReg64 src = x) (address : u.readReg64 (.gpr ptr) + off = cell.addr s)
    (adjacent : i.val * 4 + 4 = j.val * 4)
    (dest : (layout s).base (.gpr ptr) + off = cell.addr s := by rfl) :
    Path s c t (storeCell s u cell x) (put v cell x) j (n + 1) effects := by
  have loan : WriteLoan s u (u.readReg64 (.gpr ptr) + off) 8 := by
    rw [address]
    exact write_loan e p.work.frame (cell.writable s) (cell.fits s)
  have step := Discv5.ShellSockaddr.ARM64.eval_store .windows s.pc u src ptr off .X64 loan.2
  change (userProgram s.pc).evalInst (.str .X64 src (.Offset (.gpr ptr) off)) u =
    (u.setMem (u.mem.write64 (u.readReg64 (.gpr ptr) + off) (u.readReg64 src))).advancePC at step
  rw [address, value] at step
  exact p.extend e encoding (by intro bad; cases bad) step
    ((p.work.putCell e cell x).same rfl p.work.running rfl rfl rfl rfl)
    (by change u.pc + 4#64 = _; rw [p.pc]; exact pc_step adjacent) loan (address.trans dest.symm)

def zeroPair (s u : State) (lo hi : Cell) : State :=
  (u.setMem ((u.mem.write64 (lo.addr s) 0).write64 (hi.addr s) 0)).advancePC

theorem Path.clear {i : Slot} {n : Nat} {effects : List Receipt}
    (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (lo hi : Cell) (off : Address)
    (encoding : decoded i = some (.stp .W64 .xzr .xzr (.Offset (.gpr 9) off)))
    (address : u.readReg64 (.gpr 9) + off = lo.addr s)
    (next : lo.addr s + 8#64 = hi.addr s)
    (fits : lo.offset + 16 ≤ (lo.region s).size)
    (adjacent : i.val * 4 + 4 = j.val * 4)
    (dest : (layout s).base (.gpr 9) + off = lo.addr s) :
    Path s c t (zeroPair s u lo hi) (put (put v lo 0) hi 0) j (n + 1) effects := by
  have loan : WriteLoan s u (u.readReg64 (.gpr 9) + off) 16 := by
    rw [address]
    exact write_loan e p.work.frame (lo.writable s) fits
  have first : u.mem.canWrite (u.readReg64 (.gpr 9) + off) 8 = true := by
    rw [address]
    exact (write_loan e p.work.frame (lo.writable s) (lo.fits s)).2
  have second : u.mem.canWrite (u.readReg64 (.gpr 9) + off + 8#64) 8 = true := by
    rw [address, next]
    exact (write_loan e p.work.frame (hi.writable s) (hi.fits s)).2
  have step := Discv5.ShellSockaddr.ARM64.eval_store_pair .windows s.pc u .xzr .xzr 9 off first second
  rw [address, next] at step
  have w := (p.work.putCell e lo 0).putCell e hi 0
  exact p.extend e encoding (by intro bad; cases bad) step
    (w.same rfl p.work.running rfl rfl rfl rfl)
    (by change u.pc + 4#64 = _; rw [p.pc]; exact pc_step adjacent) loan (address.trans dest.symm)

end Discv5.ShellOpen.ARM64.Windows
