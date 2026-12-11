import Proofs.Discv5NodeAddRISCV64PeerRAM

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem linked_fetch_patch {p : Placement} {initial s : Machine} {base peer : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (outside : PeerOutside p initial base peer) (byte : BitVec 8)
    (code : Region) (belongs : code ∈ codeRegions base) (aligned : code.base.toNat % 4 = 0)
    {image : List (BitVec 8)} (loaded : ImageMapped (view p initial) code.base image)
    (extent : image.length ≤ code.size)
    {site : Discv5.LoadBE.RISCV64.Site} (geometry : ValidSite image code.size site)
    (pc : s.regs.get? .PC = some (code.base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run (patch s peer byte) =
      .ok (Discv5.LoadBE.RISCV64.Encoding.fetchResult site.encoding) (patch s peer byte) := by
  let patched := patch s peer byte
  have stable := patch_stable frame.1 outside.1 byte
  have valid := entry.textValid code belongs
  have imagePatched : ImageMapped (view p patched) code.base image := by
    intro i fit
    have inside : Text base (code.base + BitVec.ofNat 64 i) :=
      ⟨code,belongs,offset_in_region valid (by omega)⟩
    exact (patch_loan_byte outside (.inl inside)).trans ((code_unchanged entry frame inside).trans (loaded i fit))
  exact fetch_site valid aligned imagePatched (entry.platform.profile patched stable.1).1
    (fun a w width span => (entry.platform.fetchRAM patched stable a w width
      (fun i fit => ⟨code,belongs,span i fit⟩)).ordinary) geometry pc

end Discv5.NodeAdd.RISCV64
