import Proofs.Discv5ShellReceiveMacOSArm64ThreadCall

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

abbrev atOffset (sp : Address) (n : Nat) := sp + BitVec.ofNat 64 n

def Apart64 (off dst : Nat) : Prop :=
  off+8 ≤ 272 ∧ dst+8 ≤ 272 ∧ (off+8 ≤ dst ∨ dst+8 ≤ off)

instance (i j : Nat) : Decidable (Apart64 i j) := by unfold Apart64; infer_instance

theorem read_saved_slot (m : Memory) (sp : Address) (off dst : Nat) (v : Address)
    (free : Apart64 off dst) :
    (m.write64 (atOffset sp dst) v).read64 (atOffset sp off) = m.read64 (atOffset sp off) := by
  apply read64_write64_disjoint
  rintro i hi ⟨j,hj,eq⟩
  exact same_offsets sp free.1 free.2.1 free.2.2 i hi j hj eq.symm

theorem preserved_word (m : Memory) (sp : Address) (off dst : Nat) (v : Address)
    (free : Apart64 off dst) :
    (m.write64 (atOffset sp dst) v).read32 (atOffset sp off) = m.read32 (atOffset sp off) := by
  apply Discv5.ENREndpoint.ARM64.read32_same
  intro i hi
  apply write64_outside
  rintro ⟨j,hj,eq⟩
  exact same_offsets sp free.1 free.2.1 free.2.2 i (by omega) j hj eq.symm

def ThreadApart (sp head : Address) :=
  ∀ j < 272, Apart (sp + BitVec.ofNat 64 j) head 8

theorem ThreadApart.free {sp head : Address} (h : ThreadApart sp head)
    (off : Nat) (fits : off+8 ≤ 272) (i : Nat) (hi : i < 8) :
    Apart (atOffset sp off + BitVec.ofNat 64 i) head 8 := by
  unfold atOffset
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by omega)

theorem ThreadApart.head {sp ptr : Address} (h : ThreadApart sp ptr)
    (m : Memory) (off : Nat) (v : Address) (fit : off+8 ≤ 272) :
    (m.write64 (atOffset sp off) v).read64 ptr = m.read64 ptr := by
  apply read64_write64_disjoint
  rintro i hi ⟨j,hj,eq⟩
  exact h.free off fit j hj i hi eq

theorem ThreadApart.stack {sp ptr : Address} (h : ThreadApart sp ptr)
    (m : Memory) (off : Nat) (v : Address) (fit : off+8 ≤ 272) :
    (m.write64 ptr v).read64 (atOffset sp off) = m.read64 (atOffset sp off) := by
  apply read64_write64_disjoint
  rintro i hi ⟨j,hj,eq⟩
  exact h.free off fit i hi j hj eq.symm

theorem ThreadApart.slot32 {sp ptr : Address} (h : ThreadApart sp ptr)
    (m : Memory) (off : Nat) (v : Address) (fit : off+8 ≤ 272) :
    (m.write64 ptr v).read32 (atOffset sp off) = m.read32 (atOffset sp off) := by
  apply Discv5.ENREndpoint.ARM64.read32_same
  intro i hi
  apply write64_outside
  rintro ⟨j,hj,eq⟩
  exact h.free off fit i (by omega) j hj eq.symm

end Timer

end Discv5.ShellReceive.MacOS.ARM64
