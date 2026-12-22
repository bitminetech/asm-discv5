import ImportedProofs.Secp256k1Sign.StepKeyFetchX86_64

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

structure RoundRun (l : LinkLayout) (exec : Word → Prop) (base : Word) (b : Stream)
    (s : Cpu) (p n : Nat) (t : Cpu) : Prop where
  visit : Run l exec base s (visitPath s b p n) (execute (visitPath s b p n) s)
  tail : ResumeRun l exec base n (execute (visitPath s b p n) s) t

theorem Round.fetch (h : Round l base b s p n t) (start : inScan base b s p n)
    (g : RoundGrant P l base b s p n) (text : covers P base (bytes l).length)
    (code : Installed l exec base s) :
    RoundRun l exec base b s p n t ∧ ScanFrame P s t := by
  have kept := (visit s base start.1 start.2.toPending h.live h.bad h.ok h.port h.safe h.full).1
  have first := visit_fragment l s base start.1 start.2.toPending h.live h.bad h.ok h.port h.safe h.full kept.live
  have frame := kept.scan_frame P
  obtain ⟨resume,saved⟩ := h.replay.fetch text (code.retained frame.memory text) kept.live g.child
  exact ⟨⟨⟨code,first,rfl⟩,resume⟩,frame.trans saved⟩

def stopped (l : LinkLayout) (exec : Word → Prop) (base : Word) (b : Stream) (s : Cpu) (p n : Nat) (t : Cpu) :=
  halt l base b s p n t ∧ RoundRun l exec base b s p n t

inductive continued (l : LinkLayout) (exec : Word → Prop) (base : Word) (b : Stream)
    (s : Cpu) (p n : Nat) : Nat → Cpu → Prop where
  | advance {u size kind} (h : Round l base b s p n u) (tag : head b p n = .item size kind)
      (pc : u.rip = base+478) (live : u.ms = none) (back : canonical (base+77) = true)
      (apart : separated u n) (run : RoundRun l exec base b s p n u)
      (jump : Run l exec base u nextCode (execute nextCode u)) :
      continued l exec base b s p n size.toNat (execute nextCode u)

theorem ScanGrant.fetch (g : ScanGrant P l base b initial total) (start : inScan base b initial 0 total)
    (text : covers P base (bytes l).length) (path : Traversal (halt l base b) (more l base b) s p n t visits)
    (atLoop : Reached l base b initial total s p n) (code : Installed l exec base s) :
    Traversal (stopped l exec base b) (continued l exec base b) s p n t visits ∧ ScanFrame P s t := by
  induction path with
  | finish endStep =>
    obtain ⟨run,frame⟩ := endStep.1.fetch (atLoop.valid start) (g.round atLoop) text code
    exact ⟨.finish ⟨endStep,run⟩,frame⟩
  | @next s p n u k t visits advance rest ih =>
    have reached := atLoop.step advance
    cases advance with
    | @advance v size kind h tag pc live back apart =>
      obtain ⟨run,frame⟩ := h.fetch (atLoop.valid start) (g.round atLoop) text code
      have adv := next_effect v base pc live back
      have keep := frame.trans (adv.scan_frame P (g.next atLoop h pc).2.2.2)
      have jump := Fragment.atOffset (base := base) (l := l) 478 nextCode (next_decoded l)
        (by decide +kernel) pc keep.live
      obtain ⟨tail,finalFrame⟩ := ih reached (code.retained keep.memory text)
      exact ⟨.next (.advance h tag pc live back apart run
        ⟨code.retained frame.memory text,jump,rfl⟩) tail,keep.trans finalFrame⟩

end Discv5.Step.X86_64
