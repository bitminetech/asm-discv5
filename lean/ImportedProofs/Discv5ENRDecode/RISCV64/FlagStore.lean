import ImportedProofs.Discv5ENRDecode.RISCV64.ActionRegs

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

open Crypto.ARM64.Imported (caller_region_read)

theorem Buffers.read_output (b : Buffers s input size) (reads : Readable u.mem (outputBuffer s)) (d : Nat)
    (fit : d + 8 ≤ 3208) (alignment : d % 8 = 0) :
    (Access.read (s.reg 12 + BitVec.ofNat 64 d) .double).permitted u.mem = true := by
  have w := caller_region_read _ _ reads.valid reads.reads d 8 fit
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  constructor
  · have aligned := b.arguments 12 (by decide)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact w


def setFlag (s : CPU) (m : Memory) (mask : Addr) :=
  m.write64 (s.reg 12 + 120#64) (m.read64 (s.reg 12 + 120#64) ||| mask)

def setPort (s : CPU) (m : Memory) (slot : Nat) (mask x : Addr) :=
  setFlag s (m.write64 (s.reg 12 + BitVec.ofNat 64 slot) x) mask

theorem WritesOutput.trans (a : WritesOutput s u v) (b : WritesOutput s v t) : WritesOutput s u t :=
  fun p h => (b p h).trans (a p h)

theorem Buffers.flag_frame (b : Buffers s input size) (mask : Addr)
    (mem : v.mem = setFlag s u.mem mask) : WritesOutput s u v :=
  b.write_output_frame 120 _ (by decide) mem

theorem Buffers.port_frame (b : Buffers s input size) (slot : Nat) (mask x : Addr)
    (fit : slot + 8 ≤ 3208) (mem : v.mem = setPort s u.mem slot mask x) : WritesOutput s u v := by
  let middle := {u with mem := u.mem.write64 (s.reg 12 + BitVec.ofNat 64 slot) x}
  have left : WritesOutput s u middle := b.write_output_frame slot x fit rfl
  exact left.trans (b.flag_frame mask mem)

def plan524 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨4, (fetchGranules (linkedAddress linked + 524#64) 4 ++ [.read (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 528#64) 4 ++
    (fetchGranules (linkedAddress linked + 532#64) 4 ++ [.write (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 536#64) 2⟩

def plan602 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨5, (fetchGranules (linkedAddress linked + 602#64) 4 ++ [.write (s.reg 12 + 88#64) .double]) ++
    (fetchGranules (linkedAddress linked + 606#64) 4 ++ [.read (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 610#64) 4 ++
    (fetchGranules (linkedAddress linked + 614#64) 4 ++ [.write (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 618#64) 2⟩

def plan646 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨4, (fetchGranules (linkedAddress linked + 646#64) 4 ++ [.read (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 650#64) 4 ++
    (fetchGranules (linkedAddress linked + 654#64) 4 ++ [.write (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 658#64) 2⟩

def plan734 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨5, (fetchGranules (linkedAddress linked + 734#64) 4 ++ [.write (s.reg 12 + 112#64) .double]) ++
    (fetchGranules (linkedAddress linked + 738#64) 4 ++ [.read (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 742#64) 4 ++
    (fetchGranules (linkedAddress linked + 746#64) 4 ++ [.write (s.reg 12 + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 750#64) 2⟩

theorem Cursor.at524 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at524.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept524 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at602 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at602.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept602 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at646 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at646.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept646 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at734 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at734.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept734 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Discv5.ENRDecode.RISCV64
