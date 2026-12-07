import LeanRV64D.Fetch
import LeanRV64D.VmemUtils
import Proofs.Baseline

noncomputable section

namespace Discv5.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline

abbrev RAMMachine := SequentialState RegisterType trivialChoiceSource

def put (s : RAMMachine) (r : Register) (v : RegisterType r) : RAMMachine :=
  { s with regs := s.regs.insert r v }

/-- The OS/board boundary projects accessible virtual memory onto ordinary RAM. The projection
is a virtual byte view of this Linux task, not an identity physical mapping. It requires stable
page tables and access permissions, no memory-mapped I/O, and a normal successful access
without page-table or other architectural state mutation. For example, hardware reference bits
must already be installed, or their bookkeeping must be outside this projection. The pinned
Sail fetch and load functions consume this boundary below. -/
structure LinuxMapping where
  byteAt : Address → BitVec 8
  executable : Address → Prop
  readable : Address → Prop

/-- A little-endian read of a projected virtual-memory granule. -/
def mappedBytes (mapping : LinuxMapping) (a : Address) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | 1 => mapping.byteAt a
  | n + 2 => mappedBytes mapping (a + 1#64) (n + 1) ++ mapping.byteAt a

def Span (region : Region) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, region.Contains (address + BitVec.ofNat 64 i)

structure OrdinaryRead (mapping : LinuxMapping) (s : RAMMachine)
    (address : Address) (width : Nat) (access : MemoryAccessType mem_payload) : Prop where
  mapped : ∃ physical : BitVec 64,
    (translateAddr (.Virtaddr address) access).run s =
      .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s ∧
    (mem_read access .PBMT_PMA (.Physaddr physical) width false false false).run s =
      .ok (.Ok (mappedBytes mapping address width)) s

end Discv5.RISCV64.LinuxRAM
