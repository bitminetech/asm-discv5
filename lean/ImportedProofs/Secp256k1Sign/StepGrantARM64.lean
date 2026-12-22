import ImportedProofs.Secp256k1Sign.StepKeySavedARM64
import ImportedProofs.Secp256k1Sign.StepRoundARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open OwnedKey.ARM64 (Entry stack)

structure KeyGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (s : State) (n : Nat) : Prop where
  entry : Entry (keyEntry l base s)
  sep : ∀ a, P a → ¬(stack (keyEntry l base s)).Contains a
  region : ∀ i < n, ¬(stack (keyEntry l base s)).Contains (position s + BitVec.ofNat 64 i)

structure RoundGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat) : Prop where
  read : ∀ j : Nat, j+8 ≤ n → j%8 = 0 →
    s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true
  child : let t := runDecoded (visitPath s b p n) s
          t.pc = base+380 → KeyGrant P l base t n

theorem RoundGrant.run {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream} {s : State} {p n : Nat}
    (g : RoundGrant P l base b s p n) (start : inScan base b s p n) :
    ∃ t, Round l base b s p n t ∧ ScanFrame P s t := by
  let t := runDecoded (visitPath s b p n) s
  have f : Frame s t := (visit s base start.1 start.2.toPending g.read).1
  have saved := f.scan_frame P
  have resume : ∃ u, Resumed l base n t u ∧ ScanFrame P s u := by
    by_cases pc : t.pc = base+380
    · have h := g.child pc
      obtain ⟨u,tr,done,_⟩ := owned_terminates _ h.entry
      have call : KeyRun l base t u n tr := ⟨h.entry,done,h.region⟩
      exact ⟨_,.call pc call,saved.trans (call.resumed h.sep)⟩
    · exact ⟨_,.skip pc,saved⟩
  obtain ⟨u,replay,frame⟩ := resume
  exact ⟨u,⟨g.read,replay⟩,frame⟩

end Discv5.Step.ARM64
