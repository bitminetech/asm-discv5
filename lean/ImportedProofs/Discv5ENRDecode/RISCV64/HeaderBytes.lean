import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderRegisters
import ImportedProofs.Discv5ENRDecode.RISCV64.HashProjection

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

namespace HeaderCall
open Discv5.RLPHeader.RISCV64 (Entry Completed output pointer inputValue tag link textRegion
  Kept LinuxBoundary callTrace Granted OutputBacking)
open Discv5.RLPHeader.RISCV64.Scheduled (Authority PreservesSlots Run text_offset)
open Discv5.StoreBE.RISCV64 (Placement outputMemory outputMemory_get virtualMemory)
open Discv5.RLPHeader (ethlibReference ethlibReference_eq)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)
variable {p : Placement} {serial : RegisterMachine}

noncomputable def returned (layout : TranslatedMemory) (u : CPU) (serial : RegisterMachine) : CPU :=
  HashCall.project u (projectedCPU serial (projectedMemory layout serial u.mem))

theorem returned_view (view : VirtualState layout m u) (slots : PreservesSlots m serial)
    (pc : serial.regs.get? .PC = some (link m)) :
    VirtualState layout serial (returned layout u serial) := by
  have regs := registers view slots pc (projectedMemory layout serial u.mem)
  refine ⟨⟨regs.pc, regs.gprs⟩, ?_⟩
  intro x hx
  rw [returned, HashCall.project_byte]
  exact (projected_read hx).symm

theorem Mapping.outside (g : Mapping layout ram p linked start s)
    (a : Arguments linked s input rows m) (small : input.bytes.size ≤ 300)
    (view : VirtualState layout m u) (entry : Entry p m (headerAddress linked))
    (run : Completed p (headerAddress linked) m serial (callTrace m (headerAddress linked)))
    (x : Addr) (away : ¬(output m).Contains x) :
    (returned layout u serial).mem.cells x = u.mem.cells x := by
  classical
  apply if_pos
  change (projectedMemory layout serial u.mem).read8 x = _
  by_cases seen : layout.observed x
  · have free : ¬OutputBacking p m (layout.backing x).toNat := by
      intro hit
      obtain ⟨b, hb, eq⟩ := g.backing entry hit
      exact away ((g.exclusive b (a.inside small hb) x seen eq).symm ▸ hb)
    rw [projected_read seen,
      (_root_.RISCV64.discv5_rlp_header.equal.memorySafety _ _ _ _ _ entry run).2.1 _ free]
    exact view.ram x seen
  · apply read8_of_cell
    simp [projectedMemory, seen]

theorem header_distinct (entry : Entry p m (headerAddress linked)) :
    ∀ j k, j < (output m).size → k < (output m).size → j ≠ k →
      p.physical (pointer m + BitVec.ofNat 64 j) ≠ p.physical (pointer m + BitVec.ofNat 64 k) := by
  intro j k hj hk ne eq
  have same := entry.platform.distinct _ _ (zero_region_byte entry.outputExtent hj)
    (zero_region_byte entry.outputExtent hk) eq
  have fit : (pointer m).toNat + (output m).size < 2^64 := entry.pointerNoWrap
  change pointer m + BitVec.ofNat 64 j = pointer m + BitVec.ofNat 64 k at same
  have h := congrArg BitVec.toNat same
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

theorem Mapping.bytes (g : Mapping layout ram p linked start s)
    (a : Arguments linked s input rows m) (small : input.bytes.size ≤ 300)
    (entry : Entry p m (headerAddress linked))
    (run : Completed p (headerAddress linked) m serial (callTrace m (headerAddress linked))) :
    octets (returned layout u serial).mem (scratchPtr s 72) (headerSize input.bytes rows) =
      (contentHeader input.bytes rows).map UInt8.ofBitVec := by
  obtain ⟨writes, _⟩ := _root_.RISCV64.discv5_rlp_header.equal.reference _ _ _ _ _ entry run
  rw [a.bytes] at writes
  have size : (contentHeader input.bytes rows).length = (output m).size := by rw [a.region]; rfl
  apply List.ext_getElem
  · simp [octets, headerSize]
  · intro i hi hj
    have bound : i < (contentHeader input.bytes rows).length := by simpa using hj
    have seen := g.data _ (a.inside small (zero_region_byte entry.outputExtent (bound.trans_eq size)))
    have read := outputMemory_get p m (pointer m) (contentHeader input.bytes rows) i bound
      (by rw [size]; exact header_distinct entry)
    rw [← writes, g.address] at read
    simp only [octets, List.getElem_map, List.getElem_range]
    rw [returned, HashCall.project_byte, ← a.dest]
    have cell := projected_read (out := serial) (mem := u.mem) seen
    rw [show (output m).base = pointer m from rfl, read] at cell
    exact congrArg UInt8.ofBitVec cell

end HeaderCall

end Discv5.ENRDecode.RISCV64
