import ImportedProofs.Secp256k1Sign.StepScanFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordChange.RISCV64 (projection)

variable {l : LinkLayout} {base : Word} {s t initial : CPU} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

theorem budget_fragment (l : LinkLayout) (pc : s.pc = base+358) :
    Fragment l base s (budgetPath (actionSize s)) := by
  have first := Fragment.atIndex (base := base) l 116 358 (fixedCode.map ordinary)
    rfl ⟨fun _ => rfl,⟨fun _ => rfl,⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩⟩⟩ pc
  rw [budgetPath]
  split
  · exact first
  next enough =>
    have ip := (fixed_effect s base pc).1
    rw [if_neg enough] at ip
    exact first.extend 121 374 slotsCode rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ ip

def capacityOps (base : Word) (s : CPU) :=
  if s.pc = base+358 then budgetPath (actionSize s) else []

theorem capacity_run (code : Installed l base s) :
    Run l base s (capacityOps base s) (afterScan base s) := by
  unfold capacityOps afterScan
  split
  next pc => exact ⟨code,budget_fragment l pc,rfl⟩
  · exact ⟨code,.empty,rfl⟩

theorem ScanGrant.checked (g : ScanGrant P l base b s total)
    (start : inScan base b s 0 total) (text : covers P base (bytes l).length)
    (code : Installed l base s) (zero : counter s = 0)
    {scratch : Nat} (space : 65536 ≤ scratch)
    (protect : ∀ i < 8, P (s.reg 21 + BitVec.ofNat 64 i)) :
    ∃ t visits, Traversal (stopped l base b) (continued l base b) s 0 total t visits ∧
      Run l base t (capacityOps base t) (afterScan base t) ∧
      visits ≤ total/16+1 ∧ ScanFrame P s (afterScan base t) ∧
      CapacityExit (afterScan base t) base (preflight scratch b total (actionSize s).toNat) := by
  obtain ⟨t,k,path,fetch,f,loaded⟩ := g.fetch start .start text code
  obtain ⟨bound,res⟩ := scan_result path start
  rw [zero] at res
  refine ⟨t,k,fetch,capacity_run loaded,bound,?_⟩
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
    rw [Nat.zero_add] at num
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
