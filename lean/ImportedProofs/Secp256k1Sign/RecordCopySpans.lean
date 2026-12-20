import ImportedProofs.Secp256k1Sign.RecordBody

namespace Discv5.RecordBuild
open Discv5.Baseline (Address Region)
open Arm64 (Memory)

set_option maxHeartbeats 1200000

structure CopySpans (src dst : Region) (fromAddr toAddr : Address) (n : Nat) : Prop where
  read : Slice src ⟨fromAddr,n⟩
  write : Slice dst ⟨toAddr,n⟩
  away : (⟨fromAddr,n⟩ : Region).Disjoint ⟨toAddr,n⟩

def scratchInput (work : Address) : Region := ⟨work,1408⟩
def scratchOutput (work : Address) := window work 1408 704

variable {state work : Address} {n : Nat} {m : Memory} {bs : Bytes}

theorem Envelope.copy_spans (kind : Envelope) (space : Space state work) (small : n ≤ 233) :
    CopySpans (scratchInput work) (scratchOutput work) work (kind.cursor work n) n := by
  obtain ⟨r,w,fit,apart⟩ := kind.body_slices space small
  obtain ⟨lo,hi⟩ := kind.body_bounds small
  have room := space.workValid
  refine ⟨⟨r.valid,?_⟩,⟨w.valid,?_⟩,apart⟩
  · intro q h
    simp only [scratchInput,Region.Contains] at *
    omega
  intro q h
  simp only [scratchOutput,window,cursor,Region.Contains,
    offset_nat (by omega : work.toNat + 1408 < 2^64),
    offset_nat (by omega : work.toNat + kind.start n < 2^64)] at h ⊢
  omega

theorem Space.publish_spans (space : Space state work) (small : n ≤ 300) :
    CopySpans ⟨work,2112⟩ ⟨state,2096⟩ (work+1808) (state+192) n := by
  have r := window_slice (start := 1808) (len := n) space.workValid (by decide) (by omega)
  have w := window_slice (start := 192) (len := n) space.stateValid (by decide) (by omega)
  exact ⟨r,w,fun q h k => space.disjoint q (w.contained q k) (r.contained q h)⟩

theorem Space.stage_length (space : Space state work) (small : bs.length ≤ 300)
    (buf : Buffer m (work + 1808) bs) :
    Buffer (m.write64 (state + 184) (BitVec.ofNat 64 bs.length)) (work + 1808) bs := by
  apply buf.keep
  intro i hi
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro j eq
  apply space.away (show 184+j.val < 2096 by omega) (show 1808+i < 2112 by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc]
  exact eq.symm

end Discv5.RecordBuild
