import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderBytes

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

structure Receipt (layout : TranslatedMemory) (ram : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (m : RegisterMachine) (peers : List (Option (PeerWrite layout ram)))
    (out : RegisterMachine) : Prop extends Run layout ram p (headerAddress linked) m peers out where
  bound : (callTrace m (headerAddress linked)).length ≤ 74
  count : peers.length = (callTrace m (headerAddress linked)).length
  safety : ∀ ev ∈ callTrace m (headerAddress linked), Granted p (headerAddress linked) m ev
  owned : ∃ serial, RAMFrame layout.owned m serial ∧ out = applyHistory peers.reverse serial

structure Effect (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (u v : CPU) : Prop where
  pc : v.pc = linkedAddress linked + 938#64
  kept : ∀ r ∈ saved, v.reg r = u.reg r
  pointer : v.reg 10 = scratchPtr s (suffixSlot input.bytes rows)
  content : octets v.mem (scratchPtr s 72) (headerSize input.bytes rows) =
    (contentHeader input.bytes rows).map UInt8.ofBitVec
  frame : ∀ x, ¬(span s 2).Contains x → v.mem.cells x = u.mem.cells x
  reads : KeepsReads u v

theorem Mapping.execute (g : Mapping layout ram p linked start s)
    (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (st : ScanState linked s input rows u)
    (args : HeaderArgs linked s input rows u) (small : input.bytes.size ≤ 300)
    (ticks : peers.length = (callTrace m (headerAddress linked)).length) :
    ∃ out v, Receipt layout ram p linked m peers out ∧ Live layout ram start s out v ∧
      Effect linked s input rows u v := by
  have entry := g.admit env here st args small
  have a := params args here.view
  obtain ⟨serial, complete, slots, bound, paths⟩ :=
    Discv5.RLPHeader.RISCV64.Scheduled.execute entry (g.authority a small)
  have path := paths peers ticks
  have owned := g.frame a small entry complete
  have stable : RAMFrame ram m serial :=
    fun x h => owned x (fun hit => h (env.platform.ownsOrdinary x hit))
  have safe := (_root_.RISCV64.discv5_rlp_header.equal.memorySafety _ _ _ _ _ entry complete).1
  obtain ⟨ret, _, _, k⟩ := _root_.RISCV64.discv5_rlp_header.equal.abi _ _ _ _ _ entry complete
  have effects : NativeEffects m serial := ⟨k.effects, k.tags, k.choice, k.counter⟩
  have view := returned_view here.view slots ret
  refine ⟨_, returned layout u serial, ⟨path, bound, ticks, safe, serial, owned, rfl⟩,
    ⟨applyHistory_view peers.reverse view,
      (here.system.trans (sys k)).trans (applyHistory_system _ _),
      (here.frame.trans stable).trans (applyHistory_frame _ _),
      (here.effects.trans effects).trans (history_effects _ _),
      (fun x => (here.perms x).trans (HashCall.project_perm u _ x)), here.fixed.trans (by
        intro r h
        exact unchanged here.view k _ r (by rcases h with rfl | rfl <;> decide))⟩,
    ⟨?_, unchanged here.view k _, ?_, g.bytes a small entry complete, ?_, HashCall.project_reads u _⟩⟩
  · change (serial.regs.get? .PC).getD 0 = _
    rw [ret, a.ra, resumePC, callPC, BitVec.add_assoc]; rfl
  · have last := (_root_.RISCV64.discv5_rlp_header.equal.reference _ _ _ _ _ entry complete).2
    rw [a.dest, a.bytes] at last
    have eq := x10_of_view view.regs
    rw [last] at eq
    rw [← Option.some.inj eq, suffixSlot, scratchPtr, scratchPtr, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  · exact fun x h => g.outside a small here.view entry complete x (fun hit => h (a.inside small hit))

end HeaderCall

end Discv5.ENRDecode.RISCV64
