import ImportedProofs.Secp256k1Sign.StepKeyFetchARM64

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

structure RoundRun (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat)
    (t : State) : Prop where
  visit : Run l base s (decodedEvents (visitPath s b p n) s) (runDecoded (visitPath s b p n) s)
  tail : ResumeRun l base n (runDecoded (visitPath s b p n) s) t

theorem Round.fetch (h : Round l base b s p n t) (start : inScan base b s p n)
    (g : RoundGrant P l base b s p n) (text : Protects P l base)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem) :
    RoundRun l base b s p n t ∧ ScanFrame P s t := by
  have kept := (visit s base start.1 start.2.toPending h.read).1
  have first := (visit_fragment l s base start.1 start.2.toPending h.read).run code (kept.live.trans live)
  obtain ⟨resume,saved⟩ := h.replay.fetch text (first.keeps_code code) g.child
  exact ⟨⟨first,resume⟩,(kept.scan_frame P).trans saved⟩

def stopped (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat) (t : State) :=
  halt l base b s p n t ∧ RoundRun l base b s p n t

inductive continued (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat) :
    Nat → State → Prop where
  | advance {u size kind} (h : Round l base b s p n u) (tag : head b p n = .item size kind)
      (pc : u.pc = base+444) (read : u.mem.canRead (position u) 8 = true)
      (run : RoundRun l base b s p n u)
      (jump : Run l base u (decodedEvents nextCode u) (runDecoded nextCode u)) :
      continued l base b s p n size.toNat (runDecoded nextCode u)

theorem ScanGrant.fetch (g : ScanGrant P l base b initial total) (start : inScan base b initial 0 total)
    (text : Protects P l base) (path : Traversal (halt l base b) (more l base b) s p n t visits)
    (atLoop : Reached l base b initial total s p n) (live : s.status = .Running)
    (code : (image l base).CodeLoaded s.mem) :
    Traversal (stopped l base b) (continued l base b) s p n t visits ∧ ScanFrame P s t := by
  induction path with
  | finish endStep =>
    obtain ⟨run,frame⟩ := endStep.1.fetch (atLoop.valid start) (g.round atLoop) text live code
    exact ⟨.finish ⟨endStep,run⟩,frame⟩
  | @next s p n u k t visits step rest ih =>
    have reached := atLoop.step step
    cases step with
    | @advance v size kind h tag pc read =>
      obtain ⟨run,frame⟩ := h.fetch (atLoop.valid start) (g.round atLoop) text live code
      have adv := next_effect v base pc read
      have keep := frame.trans (adv.scan_frame P)
      have nextLive := keep.live.trans live
      have jump := (Fragment.atIndex (base := base) l 111 nextCode rfl (by decide +kernel) pc).run
        (frame.loaded text code) nextLive
      obtain ⟨tail,finalFrame⟩ := ih reached nextLive (jump.keeps_code (frame.loaded text code))
      exact ⟨.next (.advance h tag pc read run jump) tail,keep.trans finalFrame⟩

end Discv5.Step.ARM64
