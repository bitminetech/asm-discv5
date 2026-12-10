import Proofs.Discv5ShellCloseARM64MacOSGrants
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span Within)
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same canRead_same)
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch write8_perm)

set_option maxRecDepth 7500
set_option maxHeartbeats 2500000

def Away (p a : Address) (n : Nat) : Prop :=
  ∀ i < n, p + BitVec.ofNat 64 i ≠ a

theorem cellsPatch (s : State) (a p : Address) (b : BitVec 8) (width : Nat)
    (apart : Away p a width) :
    ∀ i < width, (patch s a b).mem.cells (p + BitVec.ofNat 64 i) = s.mem.cells (p + BitVec.ofNat 64 i) := by
  intro i fit
  simp [patch, State.setMem, Memory.write8, apart i fit]

theorem permPatch (s : State) (a p : Address) (b : BitVec 8)
    (permission : Option Perm → Bool) (width : Nat) :
    (patch s a b).mem.allPerm permission p width = s.mem.allPerm permission p width := by
  exact permissions_unchanged (fun addr => write8_perm s.mem a addr b) permission p width

theorem fetchPatch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (apart : Away s.pc a 4) :
    (program base).fetchMem (patch s a b).mem (patch s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have code := read32_same s.pc (cellsPatch s a s.pc b 4 apart)
  change (program base).fetchMem (patch s a b).mem s.pc = _
  simp only [Program.fetchMem, Memory.canExec, permPatch, code]
  rfl

theorem storePatch (s : State) (a p : Address) (b : BitVec 8) (v : Address) (apart : Away p a 8) :
    (s.mem.write8 a b).write64 p v = (s.mem.write64 p v).write8 a b := by
  rw [write64_bytes, write64_bytes]
  exact writeBytes_commute_patch s.mem p a (wordBytes v) b (fun i fit => (apart i fit).symm)

theorem awaySecond {p a : Address} (h : Away p a 16) : Away (p+8#64) a 8 := by
  intro i small eq
  apply h (8+i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact eq

theorem awayFirst {p a : Address} (h : Away p a 16) : Away p a 8 :=
  fun i fit => h i (by omega)

theorem observePatch (i : Instr) (s : State) (a : Address) (b : BitVec 8) :
    observe (patch s a b) i = observe s i := by
  unfold observe
  split <;> rfl

theorem awayRead {s : State} {e : Observation} {a p : Address} {width : Nat}
    (peer : PeerByte s a) (grant : Granted s e) (reading : (p,width) ∈ e.reads) :
    Away p a width := by
  obtain ⟨r, member, span⟩ := (grant.2.1 _ _ reading).1
  intro i small eq
  exact peer.1 r (List.mem_append_right _ member) (eq ▸ span i small)

theorem awayWrite {s : State} {e : Observation} {a p : Address} {width : Nat}
    (peer : PeerByte s a) (grant : Granted s e) (writing : (p,width) ∈ e.writes) :
    Away p a width := by
  obtain ⟨r, member, span⟩ := (grant.2.2 _ _ writing).1
  intro i small eq
  apply peer.1 r (List.mem_append_right _ ?_) (eq ▸ span i small)
  simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [readRegions, loaderData]

end Discv5.ShellClose.ARM64.MacOS
