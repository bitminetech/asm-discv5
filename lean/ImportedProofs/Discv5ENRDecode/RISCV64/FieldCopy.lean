import ImportedProofs.Discv5ENRDecode.RISCV64.MoveOutput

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

open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Discv5.Baseline (Region)
variable {src dst : Addr} {slot : Nat}

theorem Reading.move_call (r : Reading linked s input rows u) (atSite : MoveSite site)
    (pc : u.pc = callPC linked site) (b : Buffers s input size)
    (fit : value.offset + n ≤ input.bytes.size) (space : slot + n ≤ 3208)
    (ptr : u.reg 10 = fieldPtr s slot) (source : u.reg 11 = payloadStart s input value)
    (len : u.reg 12 = BitVec.ofNat 64 n) :
    let child := callState linked site u
    Follows linked u (jalPlan linked site) child ∧ Reading linked s input rows child ∧
      ScanKept u child ∧ MoveArgs linked site (payloadStart s input value) (fieldPtr s slot) n child := by
  obtain ⟨member, destEq, _, _⟩ := atSite.binding linked
  obtain ⟨dest, link, k, _⟩ := call_state linked site u
  have passed := r.call site
  refine ⟨(call_run r.image member pc).1, passed, callKept linked site u, atSite, dest.trans destEq,
    link, ?_, (k 11 (by decide)).trans source, (k 10 (by decide)).trans ptr, (k 12 (by decide)).trans len,
    by omega, b.wire_range fit, regionSlice_valid _ slot n b.output.valid space, ?_⟩
  · change ((callState linked site _).reg 2#5).toNat % 16 = 0
    rw [passed.cursor.stack]; exact b.frame_aligned
  · intro a hit out
    obtain ⟨_, _, _, inside⟩ := b.inputLayout
    exact b.inputOutput a ⟨regionSlice_inside _ (input.offset + value.offset) n b.record.valid
      (by change _ ≤ input.size; omega) a hit, b.field_inside space a out⟩

theorem Cursor.at512 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at512.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept512 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at634 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at634.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept634 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at796 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at796.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept796 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan512 (linked : LinkedImage) : Plan :=
  ⟨3, fetchGranules (linkedAddress linked + 512#64) 4 ++
    fetchGranules (linkedAddress linked + 516#64) 2 ++
    fetchGranules (linkedAddress linked + 518#64) 2⟩

def plan634 (linked : LinkedImage) : Plan :=
  ⟨3, fetchGranules (linkedAddress linked + 634#64) 4 ++
    fetchGranules (linkedAddress linked + 638#64) 2 ++
    fetchGranules (linkedAddress linked + 640#64) 2⟩

def plan796 (linked : LinkedImage) : Plan :=
  ⟨3, fetchGranules (linkedAddress linked + 796#64) 4 ++
    fetchGranules (linkedAddress linked + 800#64) 2 ++
    fetchGranules (linkedAddress linked + 802#64) 4⟩

end Discv5.ENRDecode.RISCV64
