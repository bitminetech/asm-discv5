import ImportedProofs.Discv5ENRDecode.RISCV64.Sites
import Proofs.RISCV64LinuxRAM

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.RISCV64.LinuxRAM (run_pure run_bind run_map)

def Decodes (m : Machine) (sites : List Site) : Prop :=
  ∀ site ∈ sites, site.encoding.decode.run m = .ok site.instr m


end Discv5.ENRDecode.RISCV64
