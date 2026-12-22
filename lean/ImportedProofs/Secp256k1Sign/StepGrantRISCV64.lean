import ImportedProofs.Secp256k1Sign.StepKeySavedRISCV64
import ImportedProofs.Secp256k1Sign.StepKeyProjectionRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open RecordBuild.Change (window)
open Discv5.Bucket.RISCV64 (Placement)
open OwnedKey.RISCV64 (Entry OwnedPhysical)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

def KeyGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (s : CPU) (n : Nat) : Prop :=
  ∃ (p : Placement) (layout : TranslatedMemory) (m : RegisterMachine),
    VirtualState layout m (entryState l .ownedKey base s) ∧
    Entry p m (base + relative l .ownedKey) ∧
    (∀ a, P a → layout.observed a ∧ ¬OwnedPhysical p m (layout.backing a)) ∧
    (∀ i < n, let a := s.reg 22 + BitVec.ofNat 64 i
      layout.observed a ∧ ¬OwnedPhysical p m (layout.backing a)) ∧
    (∀ i < (s.reg 11).toNat,
      (Discv5.Bucket.RISCV64.view p m).byteAt (s.reg 10 + BitVec.ofNat 64 i) =
        window s.mem.read8 (s.reg 10) i)

structure RoundGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) : Prop where
  child : let t := execute (visitPath s b p n) s
          t.pc = base+300 → KeyGrant P l base t n

theorem RoundGrant.run {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream} {s : CPU} {p n : Nat}
    (g : RoundGrant P l base b s p n) (start : inScan base b s p n) :
    ∃ t, Round l base b s p n t ∧ ScanFrame P s t := by
  let t := execute (visitPath s b p n) s
  have f : Frame s t := (visit s base start.1 start.2.toPending).1
  have saved := f.scan_frame P
  have resume : ∃ u, Resumed l base n t u ∧ ScanFrame P s u := by
    by_cases pc : t.pc = base+300
    · obtain ⟨place,layout,m,v,e,sep,region,bytes⟩ := g.child pc
      obtain ⟨out,tr,done,_⟩ := owned_terminates _ _ _ e
      have mapped := (key_projection v e done).mapped
      have call : KeyRun l base t _ n place layout m out tr := ⟨v,mapped,e,done,region,bytes⟩
      exact ⟨_,.call pc call,saved.trans (call.resumed sep pc)⟩
    · exact ⟨_,.skip pc,saved⟩
  obtain ⟨u,replay,frame⟩ := resume
  exact ⟨u,⟨replay⟩,frame⟩

end Discv5.Step.RISCV64
