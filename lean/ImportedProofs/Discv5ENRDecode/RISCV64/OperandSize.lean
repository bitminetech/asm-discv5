import ImportedProofs.Discv5ENRDecode.RISCV64.Grants

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


private def checkOffset (site : Site) : Bool :=
  (localOp site.encoding.width site.instr).any LocalOp.fits

theorem VirtualLocalAt.fits {linked : LinkedImage} {base : Addr} {s : CPU}
    {site : Site} {op : LocalOp} (atSite : VirtualLocalAt linked base s site op) :
    op.fits = true := by
  have all : (sites linked).all checkOffset = true := by cases linked <;> decide +kernel
  have h := List.all_eq_true.mp all _ atSite.member
  simpa only [checkOffset, atSite.projection, Option.any_some] using h

end Discv5.ENRDecode.RISCV64
