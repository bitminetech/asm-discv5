import ImportedProofs.Secp256k1Sign.StepVisitFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open private routine_fetch from Proofs.Poly1305.ARM64Replay

variable {l : LinkLayout} {base : Word} {s t : State} {P : Word → Prop}

def Protects (P : Word → Prop) (l : LinkLayout) (base : Word) :=
  ∀ i < (image l base).code.length, P ((image l base).base + BitVec.ofNat 64 i)

theorem ScanFrame.loaded (f : ScanFrame P s t)
    (text : Protects P l base) (code : (image l base).CodeLoaded s.mem) :
    (image l base).CodeLoaded t.mem := by
  obtain ⟨align,fit,bytes⟩ := codeLoaded_iff.mp code
  refine codeLoaded_iff.mpr ⟨align,fit,?_⟩
  intro i hi
  simpa only [Memory.read8,Memory.perm,Memory.isLazyFree,f.cells _ (text i hi)] using bytes i hi

theorem branch_run (l : LinkLayout) (e : Edge) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site e))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    Run l base s (decodedEvents [branch l e] s) (runDecoded [branch l e] s) := by
  have fit : site e < 2^64 := by cases e <;> decide
  have fetch := routine_fetch pc fit (call_decoded l e)
  exact .step (routine := ()) (.call _) live fetch (loaded_fetch_of_fetch code fetch) (.nil _ live)

theorem resume_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+384) :
    Fragment l base s (keyPath (s.readReg64 .x0)) := by
  have first := Fragment.atIndex (base := base) l 96 keyTest rfl (by decide +kernel) pc
  rw [keyPath]
  split
  next ok =>
    have ip := (key_test s base pc).1
    rw [if_pos ok] at ip
    exact first.extend 99 keyDone rfl (by decide +kernel) ip
  · exact first

inductive ResumeRun (l : LinkLayout) (base : Word) (n : Nat) (s : State) : State → Prop where
  | skip (other : s.pc ≠ base+380) : ResumeRun l base n s s
  | call {u trace} (pc : s.pc = base+380)
      (launch : Run l base s (decodedEvents [branch l .ownedKey] s) (keyEntry l base s))
      (child : KeyRun l base s u n trace)
      (resume : Run l base u (decodedEvents (keyPath (u.readReg64 .x0)) u) (keyResume u)) :
      ResumeRun l base n s (keyResume u)

theorem Resumed.fetch {n : Nat} (h : Resumed l base n s t)
    (text : Protects P l base) (code : (image l base).CodeLoaded s.mem)
    (grant : s.pc = base+380 → KeyGrant P l base s n) :
    ResumeRun l base n s t ∧ ScanFrame P s t := by
  cases h with
  | skip other => exact ⟨.skip other,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩⟩
  | @call u trace pc child =>
    have launch := branch_run l .ownedKey base s pc code child.entry.running
    rw [key_call l base s pc] at launch
    have saved := child.saved (grant pc).sep
    have entered : u.pc = base+384 := child.done.2.1
    have f := (key_path u base entered).2.2
    have path := (resume_fragment l u base entered).run (saved.loaded text code)
      (f.live.trans child.done.2.2)
    exact ⟨.call pc launch child path,child.resumed (grant pc).sep⟩

end Discv5.Step.ARM64
