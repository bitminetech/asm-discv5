import ImportedProofs.Secp256k1Sign.StepReplayX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.RecordBuild.Change (covers)

variable {l : LinkLayout} {base : Word} {s t : Cpu} {P exec : Word → Prop}

structure Run (l : LinkLayout) (exec : Word → Prop) (base : Word) (s : Cpu)
    (xs : List Instr) (t : Cpu) : Prop where
  code : Installed l exec base s
  fetched : Steps l base xs s
  final : execute xs s = t

theorem Run.replay {xs} (h : Run l exec base s xs t) (A : Crypto.Baseline.Authority)
    (scope : A.executable = exec) (sep : ∀ p, A.executable p → ¬A.writable p)
    (data : DataGrants A xs s) : (∃ events, Replay A s xs events t) ∧ Installed l exec base t := by
  subst exec
  rw [← h.final]
  exact h.fetched.replay h.code sep data

theorem resume_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+411)
    (live : s.ms = none) (bad : canonical (base+710) = true) :
    Fragment l base s (keyPath s.regs.rax) := by
  have h : Matches l keySites := key_decoded l
  have first := Fragment.atOffset (base := base) 411 keyTest (h.slice 0 _ _ rfl) (by decide +kernel) pc
  rw [keyPath]
  split
  next ok =>
    have ip := (key_test s base pc live bad).1
    rw [if_pos ok] at ip
    exact first.extend 428 keyDone (h.slice 4 _ _ rfl) (by decide +kernel) ip
  · exact first

inductive ResumeRun (l : LinkLayout) (exec : Word → Prop) (base : Word) (n : Nat) (s : Cpu) : Cpu → Prop where
  | skip (other : s.rip ≠ base+406) : ResumeRun l exec base n s s
  | call {u auth trace} (pc : s.rip = base+406)
      (fetch : Fetched exec s (branch l .ownedKey))
      (launch : step (branch l .ownedKey) s = enter l .ownedKey base s)
      (child : KeyRun l base s u n auth trace)
      (resume : Run l exec base u (keyPath u.regs.rax) (keyResume u)) :
      ResumeRun l exec base n s (keyResume u)

theorem Resumed.fetch {n : Nat} (h : Resumed l base n s t)
    (text : covers P base (bytes l).length) (code : Installed l exec base s)
    (live : s.ms = none) (grant : s.rip = base+406 → KeyGrant P l base s n) :
    ResumeRun l exec base n s t ∧ ScanFrame P s t := by
  cases h with
  | skip other => exact ⟨.skip other,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,live,fun _ _ => rfl⟩⟩
  | @call u auth trace pc bad ok child =>
    have hit := code.instruction (n := site .ownedKey) pc (call_decoded l .ownedKey).1
    have launch := call_effect l .ownedKey base s live pc child.target
    have loaded := code.retained (t := u) (child.saved (grant pc).sep).memory text
    have ip := child.done.2.1
    change u.rip = (s.mem.writeSize .q (s.regs.rsp-8) (base+411)).readSize .q (s.regs.rsp-8) at ip
    rw [Discv5.Bucket.X86_64.read_write_word] at ip
    have f := (key_path u base ip child.done.2.2 bad ok).2.2
    have path := resume_fragment l u base ip child.done.2.2 bad f.live
    exact ⟨.call pc hit launch child ⟨loaded,path,rfl⟩,child.resumed (grant pc).sep bad ok⟩

end Discv5.Step.X86_64
