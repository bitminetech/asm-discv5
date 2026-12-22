import ImportedProofs.Secp256k1Sign.StepTraverseRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def CapacityExit (t : CPU) (base : Word) : Verdict → Prop
  | .short => t.pc = base+530 ∧ t.reg 10 = 1
  | .invalid => failed base t
  | .ready es => t.pc = base+386 ∧ counter t = es.length

def afterScan (base : Word) (t : CPU) :=
  if t.pc = base+358 then execute (budgetPath (actionSize t)) t else t

theorem check_room (P : Word → Prop) (s : CPU) (base : Word)
    (pc : complete base s) :
    let t := afterScan base s
    t.pc = base + (if room (counter s) ≤ (actionSize s).toNat then 386 else 530) ∧
    t.reg 10 = 1 ∧ counter t = counter s ∧ ScanFrame P s t := by
  unfold complete at pc
  rw [afterScan,if_pos pc]
  obtain ⟨ip,status,k⟩ := budget_effect s base pc
  refine ⟨ip,status,congrArg BitVec.toNat (k.args 24 (by decide)),k.stack,k.node,
    k.args 18 (by decide),k.args 19 (by decide),k.args 20 (by decide),
    k.args 21 (by decide),k.args 23 (by decide),fun a _ => ?_⟩
  rw [k.memory]

theorem ScanGrant.capacity {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream}
    {s : CPU} {total scratch : Nat} (g : ScanGrant P l base b s total)
    (start : inScan base b s 0 total) (zero : counter s = 0) (space : 65536 ≤ scratch)
    (protect : ∀ i < 8, P (s.reg 21 + BitVec.ofNat 64 i)) :
    ∃ t visits, Traversal (halt l base b) (more l base b) s 0 total t visits ∧
      visits ≤ total/16+1 ∧ ScanFrame P s (afterScan base t) ∧
      CapacityExit (afterScan base t) base (preflight scratch b total (actionSize s).toNat) := by
  obtain ⟨t,k,path,f,bound,res⟩ := g.scan start zero
  refine ⟨t,k,path,bound,?_⟩
  rw [preflight,if_neg (Nat.not_lt.mpr space)]
  cases found : Step.scan b 0 total with
  | none =>
    rw [found] at res
    have no : t.pc ≠ base+358 := by
      have ip := res.1
      bv_omega
    rw [afterScan,if_neg no]
    exact ⟨f,res⟩
  | some es =>
    rw [found] at res
    obtain ⟨done,num,_⟩ := res
    obtain ⟨pc,err,eq,saved⟩ := check_room P t base done
    rw [num,f.actions_eq protect] at pc
    refine ⟨f.trans saved,?_⟩
    dsimp only
    split
    next short =>
      rw [if_neg (Nat.not_le.mpr short)] at pc
      exact ⟨pc,err⟩
    next enough =>
      rw [if_pos (Nat.le_of_not_lt enough)] at pc
      exact ⟨pc,eq.trans num⟩

end Discv5.Step.RISCV64
