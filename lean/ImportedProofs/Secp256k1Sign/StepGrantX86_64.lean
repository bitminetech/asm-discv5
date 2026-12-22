import ImportedProofs.Secp256k1Sign.StepKeySavedX86_64
import ImportedProofs.Secp256k1Sign.StepRoundX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open OwnedKey.X86_64 (Entry Authority)

structure KeyGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (s : Cpu) (n : Nat) : Prop where
  live : s.ms = none
  target : canonical (base + BitVec.ofInt 64 (targetOffset l .ownedKey)) = true
  entry : ∃ auth : Authority, Entry auth (enter l .ownedKey base s)
  sep : ∀ a, P a → outsideKey l base s a
  region : ∀ i < n, outsideKey l base s (position s + BitVec.ofNat 64 i)
  locals : ∀ i < 16, outsideKey l base s (s.regs.rsp + BitVec.ofNat 64 i)
  apart : ∀ i < s.regs.rsi.toNat, ∀ j < 8,
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsp - 8 + BitVec.ofNat 64 j

structure RoundGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (b : Stream) (s : Cpu) (p n : Nat) : Prop where
  live : s.ms = none
  bad : canonical (base+710) = true
  ok : canonical (base+478) = true
  port : canonical (base+314) = true
  safe : Destinations base
  full : canonical (base+491) = true
  child : let t := execute (visitPath s b p n) s
          t.rip = base+406 → KeyGrant P l base t n

theorem RoundGrant.run {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream} {s : Cpu} {p n : Nat}
    (g : RoundGrant P l base b s p n) (start : inScan base b s p n) :
    ∃ t, Round l base b s p n t ∧ ScanFrame P s t := by
  let t := execute (visitPath s b p n) s
  have f : Frame s t := (visit s base start.1 start.2.toPending g.live g.bad g.ok g.port g.safe g.full).1
  have saved := f.scan_frame P
  have resume : ∃ u, Resumed l base n t u ∧ ScanFrame P s u := by
    by_cases pc : t.rip = base+406
    · have h := g.child pc
      obtain ⟨a,entry⟩ := h.entry
      obtain ⟨u,tr,done,_⟩ := owned_terminates _ _ entry
      have call : KeyRun l base t u n a tr :=
        ⟨h.live,h.target,entry,done,h.region,h.locals,h.apart⟩
      exact ⟨_,.call pc g.bad g.ok call,saved.trans (call.resumed h.sep g.bad g.ok)⟩
    · exact ⟨_,.skip pc,saved⟩
  obtain ⟨u,replay,frame⟩ := resume
  exact ⟨u,⟨g.live,g.bad,g.ok,g.port,g.safe,g.full,replay⟩,frame⟩

end Discv5.Step.X86_64
