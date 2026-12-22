import ImportedProofs.Secp256k1Sign.StepRoomX86_64
import ImportedProofs.Secp256k1Sign.StepTraverseX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def CapacityExit (t : Cpu) (base : Word) : Verdict → Prop
  | .short => t.rip = base+710 ∧ t.regs.rax = 1
  | .invalid => failed base t
  | .ready es => t.rip = base+537 ∧ counter t = es.length

def afterScan (base : Word) (t : Cpu) :=
  if t.rip = base+491 then execute (budgetPath (actionSize t)) t else t

theorem check_room (P : Word → Prop) (s : Cpu) (base : Word)
    (pc : complete base s) (live : s.ms = none) (bad : canonical (base+710) = true) :
    let t := afterScan base s
    t.rip = base + (if room (counter s) ≤ (actionSize s).toNat then 537 else 710) ∧
    t.regs.rax = 1 ∧ counter t = counter s ∧ ScanFrame P s t := by
  unfold complete at pc
  rw [afterScan,if_pos pc]
  obtain ⟨ip,k⟩ := budget_effect s base pc live bad
  refine ⟨ip,?_,?_,?_,?_,?_,?_,?_,?_,k.direction,k.live,fun a _ => ?_⟩
  · rw [k.regs]; rfl
  · unfold counter eventCount
    rw [k.memory,k.regs]
    rfl
  all_goals first | rw [k.regs]; rfl | rw [k.memory]; rfl

theorem ScanGrant.capacity {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream}
    {s : Cpu} {total scratch : Nat} (g : ScanGrant P l base b s total)
    (start : inScan base b s 0 total) (zero : counter s = 0) (space : 65536 ≤ scratch)
    (protect : ∀ i < 8, P (s.regs.r14 + BitVec.ofNat 64 i))
    (bad : canonical (base+710) = true) :
    ∃ t visits, Traversal (halt l base b) (more l base b) s 0 total t visits ∧
      visits ≤ total/16+1 ∧ ScanFrame P s (afterScan base t) ∧
      CapacityExit (afterScan base t) base (preflight scratch b total (actionSize s).toNat) := by
  obtain ⟨t,k,path,f,bound,res⟩ := g.scan start zero
  refine ⟨t,k,path,bound,?_⟩
  rw [preflight,if_neg (Nat.not_lt.mpr space)]
  cases found : Step.scan b 0 total with
  | none =>
    rw [found] at res
    have no : t.rip ≠ base+491 := by
      have ip := res.1
      bv_omega
    rw [afterScan,if_neg no]
    exact ⟨f,res⟩
  | some es =>
    rw [found] at res
    obtain ⟨done,num,_⟩ := res
    obtain ⟨pc,err,eq,saved⟩ := check_room P t base done f.live bad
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

end Discv5.Step.X86_64
