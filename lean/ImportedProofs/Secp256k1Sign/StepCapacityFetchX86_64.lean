import ImportedProofs.Secp256k1Sign.StepScanFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.RecordBuild.Change (covers)

variable {l : LinkLayout} {base : Word} {s t : Cpu} {P exec : Word → Prop}
  {initial : Cpu} {b : Stream} {p n total visits : Nat}

theorem budget_fragment (l : LinkLayout) (pc : s.rip = base+491)
    (live : s.ms = none) (bad : canonical (base+710) = true) :
    Fragment l base s (budgetPath (actionSize s)) := by
  have h : Matches l budgetSites := budget_decoded l
  have first := Fragment.atOffset (base := base) 491 headerCode (h.slice 0 _ _ rfl)
    (by decide +kernel) pc
  rw [budgetPath]
  split
  · exact first
  next hdr =>
    obtain ⟨ip,amount,k⟩ := header_effect pc live bad
    rw [if_neg hdr] at ip
    have second := first.extend 509 fixedCode (h.slice 4 _ _ rfl) (by decide +kernel) ip
    split
    · exact second
    next fixed =>
      have nextPC := (fixed_effect ip k.live bad).1
      rw [amount,if_neg fixed] at nextPC
      exact second.extend 522 slotsCode (h.slice 6 _ _ rfl)
        (by decide +kernel) (by rw [execute_append]; exact nextPC)

def capacityOps (base : Word) (s : Cpu) :=
  if s.rip = base+491 then budgetPath (actionSize s) else []

theorem capacity_run (code : Installed l exec base s)
    (live : s.ms = none) (bad : canonical (base+710) = true) :
    Run l exec base s (capacityOps base s) (afterScan base s) := by
  unfold capacityOps afterScan
  split
  next pc =>
    have f := (budget_effect s base pc live bad).2
    exact ⟨code,budget_fragment l pc live bad f.live,rfl⟩
  · exact ⟨code,trivial,rfl⟩

theorem ScanGrant.checked (g : ScanGrant P l base b s total)
    (start : inScan base b s 0 total) (text : covers P base (bytes l).length)
    (code : Installed l exec base s) (zero : counter s = 0)
    {scratch : Nat} (space : 65536 ≤ scratch)
    (protect : ∀ i < 8, P (s.regs.r14 + BitVec.ofNat 64 i))
    (bad : canonical (base+710) = true) :
    ∃ t visits, Traversal (stopped l exec base b) (continued l exec base b) s 0 total t visits ∧
      Run l exec base t (capacityOps base t) (afterScan base t) ∧
      visits ≤ total/16+1 ∧ ScanFrame P s (afterScan base t) ∧
      CapacityExit (afterScan base t) base (preflight scratch b total (actionSize s).toNat) := by
  obtain ⟨t,k,path,bound,kept,res⟩ := g.capacity start zero space protect bad
  obtain ⟨trace,frame⟩ := g.fetch start text path .start code
  have endCode := code.retained (t := t) frame.memory text
  exact ⟨t,k,trace,capacity_run endCode frame.live bad,bound,kept,res⟩

end Discv5.Step.X86_64
