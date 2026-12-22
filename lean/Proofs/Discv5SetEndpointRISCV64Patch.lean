import Proofs.Discv5SetEndpointRISCV64Endpoint
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_outside)

theorem patch_protected_byte {p : Placement} {initial current : Machine} {base peer address : Address}
    {byte : BitVec 8} (outside : PeerOutside p initial base peer)
    (within : Protected initial base address) :
    (view p (patchRAM current peer byte)).byteAt address = (view p current).byteAt address :=
  congrArg (fun value : Option (BitVec 8) => value.getD 0) (patchRAM_outside _ _ _ _
    (fun eq => outside.2 address within (BitVec.eq_of_toNat_eq eq)))

theorem patch_stable {p : Placement} {initial current : Machine} {peer : Address} {byte : BitVec 8}
    (stable : Stable p initial current) (ordinary : p.ordinary peer) :
    Stable p initial (patchRAM current peer byte) :=
  ⟨stable.1.trans ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,stable.2.trans (RAMFrame.insert ordinary byte)⟩

theorem patch_frame {p : Placement} {initial current : Machine} {base peer : Address} {byte : BitVec 8}
    (frame : Frame p initial current) (outside : PeerOutside p initial base peer) :
    Frame p (patchRAM initial peer byte) (patchRAM current peer byte) := by
  refine ⟨⟨?_,?_⟩,?_,frame.present⟩
  · exact ⟨frame.stable.1.registers,frame.stable.1.tags,frame.stable.1.effects,frame.stable.1.cycles,frame.stable.1.choices⟩
  · constructor
    · exact fun a metadata => (patch_stable frame.stable outside.1).2 a metadata |>.trans
        ((RAMFrame.insert (s := initial) outside.1 byte a metadata).symm)
    · intro a mapped
      by_cases eq : a = peer
      · subst a
        rw [Discv5.StoreBE.RISCV64.patchRAM_at]
        rfl
      · have ne := fun h => eq (BitVec.eq_of_toNat_eq h)
        rw [patchRAM_outside _ _ _ _ ne] at mapped ⊢
        exact frame.stable.2.present a mapped
  · intro a notOwned
    by_cases eq : a = peer
    · subst a
      simp [patchRAM]
    · have natEq : a.toNat ≠ peer.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      rw [patchRAM_outside _ _ _ _ natEq,patchRAM_outside _ _ _ _ natEq]
      exact frame.outside a notOwned

end Discv5.SetEndpoint.RISCV64
