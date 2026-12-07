import Proofs.Discv5ShellClockRISCV64LinuxProgress

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

def branchState (base : Address) (i next : Slot) (take : Bool) (s : Machine) : Machine :=
  let stage := put s .nextPC (straight base i)
  put (if take then put stage .nextPC (sitePC base next) else stage) .PC (sitePC base next)

theorem branch_at {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply) (i yes no : Slot)
    (ordinary : i ≠ nestedSlot ∧ i ≠ syscallSlot)
    (live : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) i))
    (lhs rhs : GPR) (left right : Address) (knownL : lhs.read s = some left) (knownR : rhs.read s = some right)
    (sense : Bool) (imm : BitVec 13)
    (opcode : (siteAt i).scalar = .BTYPE (imm, .Regidx rhs.number, .Regidx lhs.number, if sense then .BEQ else .BNE))
    (taken : sitePC (pc initial) i + imm.signExtend 64 = sitePC (pc initial) yes)
    (fall : straight (pc initial) i = sitePC (pc initial) no) :
    let take := ((left == right) == sense)
    let next := if take then yes else no
    let t := branchState (pc initial) i next take s
    Stable p (pc initial) initial t ∧ t.regs.get? .PC = some (sitePC (pc initial) next) ∧
      t.mem = s.mem ∧ (∀ r : GPR, r.read t = r.read s) ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s
        [.user (observed (pc initial) i s)] t := by
  intro take next t
  let stage := put s .nextPC (straight (pc initial) i)
  let jump := if take then put stage .nextPC (sitePC (pc initial) next) else stage
  have atStage : stage.regs.get? .PC = some (sitePC (pc initial) i) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans here
  have stable := live.trans (putStable s .nextPC (straight (pc initial) i) rfl)
  have stableJump : Stable p (pc initial) initial jump := by
    unfold jump
    split
    · exact stable.trans (putStable stage .nextPC _ rfl)
    · exact stable
  have effect : (executeScalar (siteAt i).scalar).run stage = .ok (.Retire_Success ()) jump := by
    rw [opcode]
    have branch := run_branch stage lhs rhs left right
      ((GPR.read_nextPC s lhs _).trans knownL) ((GPR.read_nextPC s rhs _).trans knownR)
      sense imm _ atStage (fun _ => by rw [taken]; exact site_halfword e.alignment yes)
      (e.boundary.profile stage stable.1).1
    rw [branch, taken]
    unfold jump next take
    split <;> rfl
  have nextPC : jump.regs.get? .nextPC = some (sitePC (pc initial) next) := by
    unfold jump next
    split
    · exact read_put _ _ _
    · exact (read_put _ _ _).trans (congrArg some fall)
  have sameMem : t.mem = s.mem := by
    change jump.mem = s.mem
    unfold jump
    split <;> rfl
  have sameRegs (r : GPR) : r.read t = r.read s := by
    change r.read (put jump .PC _) = r.read s
    rw [GPR.read_PC]
    unfold jump
    split <;> simp only [GPR.read_nextPC, stage]
  exact ⟨stableJump.trans (putStable jump .PC _ rfl), read_put _ _ _, sameMem, sameRegs,
    plain_at e clock random i ordinary live here _ effect nextPC⟩

end Discv5.ShellClock.RISCV64.Linux
