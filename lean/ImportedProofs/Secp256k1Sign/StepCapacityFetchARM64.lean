import ImportedProofs.Secp256k1Sign.StepScanFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {l : LinkLayout} {base : Word} {s t u initial : State} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

theorem budget_fragment (l : LinkLayout) (pc : s.pc = base+460)
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    Fragment l base s (budgetPath (actionSize s)) := by
  have first := Fragment.atIndex (base := base) l 115 headerCode rfl (by decide +kernel) pc
  rw [budgetPath]
  split
  · exact first
  next hdr =>
    obtain ⟨ip,amount,_⟩ := header_effect s base pc read
    rw [if_neg hdr] at ip
    have second := first.extend 119 fixedCode rfl (by decide +kernel) ip
    split
    · exact second
    next fixed =>
      have nextPC := (fixed_effect _ base ip).1
      rw [amount,if_neg fixed] at nextPC
      exact second.extend 121 slotsCode rfl (by decide +kernel) (by rw [run_append]; exact nextPC)

def capacityOps (base : Word) (s : State) :=
  if s.pc = base+460 then budgetPath (actionSize s) else []

theorem capacity_run (l : LinkLayout) (base : Word) (s : State)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    Run l base s (decodedEvents (capacityOps base s) s) (afterScan base s) := by
  unfold capacityOps afterScan
  split
  next pc =>
    have f := (budget_effect s base pc read).2
    exact (budget_fragment l pc read).run code (f.live.trans live)
  · exact .nil _ live

theorem ScanGrant.checked (g : ScanGrant P l base b s total)
    (start : inScan base b s 0 total) (text : Protects P l base)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem)
    (zero : counter s = 0) {scratch : Nat} (space : 65536 ≤ scratch)
    (protect : ∀ i < 8, P (s.readReg64 (.gpr 23) + BitVec.ofNat 64 i))
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    ∃ t visits, Traversal (stopped l base b) (continued l base b) s 0 total t visits ∧
      Run l base t (decodedEvents (capacityOps base t) t) (afterScan base t) ∧
      visits ≤ total/16+1 ∧ ScanFrame P s (afterScan base t) ∧
      CapacityExit (afterScan base t) base (preflight scratch b total (actionSize s).toNat) := by
  obtain ⟨t,k,path,bound,frame,exit⟩ := g.capacity start zero space protect read
  obtain ⟨run,saved⟩ := g.fetch start text path .start live code
  refine ⟨t,k,run,capacity_run l base t (saved.live.trans live) (saved.loaded text code) ?_,
    bound,frame,exit⟩
  rw [saved.actions]
  exact saved.read _ _ protect read

end Discv5.Step.ARM64
