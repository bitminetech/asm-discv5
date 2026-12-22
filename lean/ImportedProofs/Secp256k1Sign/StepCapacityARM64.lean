import ImportedProofs.Secp256k1Sign.StepTraverseARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def CapacityExit (t : State) (base : Word) : Verdict → Prop
  | .short => t.pc = base+680 ∧ t.readReg64 .x0 = 1
  | .invalid => failed base t
  | .ready es => t.pc = base+496 ∧ counter t = es.length

def afterScan (base : Word) (t : State) :=
  if t.pc = base+460 then runDecoded (budgetPath (actionSize t)) t else t

theorem check_room (P : Word → Prop) (s : State) (base : Word)
    (pc : complete base s) (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    let t := afterScan base s
    t.pc = base + (if room (counter s) ≤ (actionSize s).toNat then 496 else 680) ∧
    t.readReg64 .x0 = 1 ∧ counter t = counter s ∧ ScanFrame P s t := by
  unfold complete at pc
  rw [afterScan,if_pos pc]
  obtain ⟨ip,k⟩ := budget_effect s base pc read
  refine ⟨ip,k.status,congrArg BitVec.toNat (k.args 26 (by decide)),k.stack,
    k.args 19 (by decide),k.args 20 (by decide),k.args 21 (by decide),
    k.args 22 (by decide),k.args 23 (by decide),k.args 25 (by decide),k.live,fun a _ => ?_⟩
  rw [k.memory]
  rfl

theorem ScanGrant.capacity {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream}
    {s : State} {total scratch : Nat} (g : ScanGrant P l base b s total)
    (start : inScan base b s 0 total) (zero : counter s = 0) (space : 65536 ≤ scratch)
    (protect : ∀ i < 8, P (s.readReg64 (.gpr 23) + BitVec.ofNat 64 i))
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    ∃ t visits, Traversal (halt l base b) (more l base b) s 0 total t visits ∧
      visits ≤ total/16+1 ∧ ScanFrame P s (afterScan base t) ∧
      CapacityExit (afterScan base t) base (preflight scratch b total (actionSize s).toNat) := by
  obtain ⟨t,k,path,f,bound,res⟩ := g.scan start zero
  refine ⟨t,k,path,bound,?_⟩
  rw [preflight,if_neg (Nat.not_lt.mpr space)]
  cases found : Step.scan b 0 total with
  | none =>
    rw [found] at res
    have no : t.pc ≠ base+460 := by
      have ip := res.1
      bv_omega
    rw [afterScan,if_neg no]
    exact ⟨f,res⟩
  | some es =>
    rw [found] at res
    obtain ⟨done,num,_⟩ := res
    obtain ⟨pc,err,eq,saved⟩ := check_room P t base done (by
      rw [f.actions]
      exact f.read _ _ protect read)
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

end Discv5.Step.ARM64
