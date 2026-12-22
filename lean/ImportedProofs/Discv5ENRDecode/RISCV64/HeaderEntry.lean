import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderGrant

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

theorem Mapping.admit (g : Mapping layout ram p linked start s)
    (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (st : ScanState linked s input rows u)
    (args : HeaderArgs linked s input rows u) (small : input.bytes.size ≤ 300) :
    Entry p m (headerAddress linked) := by
  have a := params args here.view
  have len := header_size (rows := rows) small
  have fit : (output m).base.toNat + (output m).size < 2^64 := by
    rw [a.region]
    have enough := env.enough
    have valid : (s.reg 11).toNat + size ≤ 2^64 := env.buffers.scratch.valid
    change (s.reg 11 + 72#64).toNat + headerSize input.bytes rows < 2^64
    rw [BitVec.toNat_add]
    change ((s.reg 11).toNat + 72) % 2^64 + _ < _
    omega
  obtain ⟨valid, aligned, even, apart⟩ := geometry linked
  refine ⟨here.view.regs.pc.trans (congrArg some args.pc), aligned, valid, fit.le, fit, ?_,
    .inr a.kind, ?_, ?_, ?_, ⟨_, x2_of_view here.view.regs, ?_⟩, ?_, by rw [a.ra]; exact even,
    by rw [a.ra]; exact apart, by rw [a.ra]; exact g.continuation, ?_⟩
  · intro i hi
    have bound := hi.trans_le (show Discv5.RLPHeader.Image.riscv64Bytes.length ≤ 68 by decide)
    have exec := (allPerm_true_iff _ (·.x) _ _).mp g.exec i bound
    unfold virtualMemory
    rw [g.address]
    exact (here.view.ram _ (g.text _ (text_offset valid bound))).trans
      ((st.frozen.executable _ exec).trans (g.image i hi))
  · rw [a.dest, ← args.pointer]; exact x10_of_view here.view.regs
  · rw [a.length, ← args.len]; exact x11_of_view here.view.regs
  · rw [a.kind, ← args.base]; exact x12_of_view here.view.regs
  · change (u.reg 2#5).toNat % 16 = 0
    rw [st.reading.cursor.stack]; exact env.buffers.frame_aligned
  · rw [a.ra, ← args.link]; exact x1_of_view here.view.regs
  · rw [a.region]; exact g.boundary m here.system here.frame _ len

theorem Mapping.backing (g : Mapping layout ram p linked start s)
    (entry : Entry p m (headerAddress linked)) {x : Addr} (hit : OutputBacking p m x.toNat) :
    ∃ b, (output m).Contains b ∧ x = layout.backing b := by
  obtain ⟨i, hi, eq⟩ := hit
  rw [g.address] at eq
  exact ⟨_, zero_region_byte entry.outputExtent hi, BitVec.eq_of_toNat_eq eq⟩

theorem Mapping.frame (g : Mapping layout ram p linked start s)
    (a : Arguments linked s input rows m) (small : input.bytes.size ≤ 300)
    (entry : Entry p m (headerAddress linked))
    (run : Completed p (headerAddress linked) m serial (callTrace m (headerAddress linked))) :
    RAMFrame layout.owned m serial := by
  have safe := _root_.RISCV64.discv5_rlp_header.equal.memorySafety _ _ _ _ _ entry run
  refine ⟨?_,safe.2.2.present⟩
  intro x away
  apply safe.2.1
  intro hit
  obtain ⟨b, hb, eq⟩ := g.backing entry hit
  exact away (eq.symm ▸ g.owns b (a.inside small hb))

end HeaderCall

end Discv5.ENRDecode.RISCV64
