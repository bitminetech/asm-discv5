import ImportedProofs.Discv5ENRDecode.RISCV64.Dispatch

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

structure Indices (u v : CPU) : Prop where
  index : v.reg 23#5 = u.reg 23#5
  previous : v.reg 24#5 = u.reg 24#5
  pairs : v.reg 25#5 = u.reg 25#5

theorem Indices.trans (a : Indices u v) (b : Indices v t) : Indices u t :=
  ⟨b.index.trans a.index, b.previous.trans a.previous, b.pairs.trans a.pairs⟩

theorem PairKept.indices (k : PairKept u v) : Indices u v :=
  ⟨k 23 (by decide), k 24 (by decide), k 25 (by decide)⟩

theorem ScanKept.indices (k : ScanKept u v) : Indices u v :=
  ⟨k.index, k.previous, k.pairs⟩

theorem callKept (linked : LinkedImage) (site : Nat) (u : CPU) :
    ScanKept u (callState linked site u) := by
  obtain ⟨_, _, k, mem⟩ := call_state linked site u
  exact ⟨mem, k 23 (by decide), k 24 (by decide), k 25 (by decide), k 26 (by decide)⟩

theorem LoadArgs.kept (a : LoadArgs linked site n u) :
    ScanKept u (loadResult u n) :=
  ⟨a.shape.2, load_kept u n 23 (by decide) (by decide) (by decide) (by decide),
    load_kept u n 24 (by decide) (by decide) (by decide) (by decide),
    load_kept u n 25 (by decide) (by decide) (by decide) (by decide),
    load_kept u n 26 (by decide) (by decide) (by decide) (by decide)⟩

theorem Cursor.at492 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at492.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept492 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at810 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at810.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept810 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan492 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 492#64) 4 ++
    fetchGranules (linkedAddress linked + 496#64) 2⟩

def plan810 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 810#64) 4⟩


theorem Reading.mark492 (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 492#64) :
    let v := Block.at492.out linked u
    Follows linked u (plan492 linked) v ∧ Reading linked s input rows v ∧ Indices u v ∧
      v.mem = u.mem ∧ v.reg 26#5 = u.reg 26#5 ||| 1#64 ∧ v.pc = linkedAddress linked + 814#64 := by
  have run := ready492 r.image pc
  obtain ⟨next, mem, mask⟩ := values492 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at492 linked) mem, ⟨kept492 linked u 23 (by decide),
    kept492 linked u 24 (by decide),
    kept492 linked u 25 (by decide)⟩, mem, mask, ?_⟩
  · rw [trace492, pc]
    simp [plan492, BitVec.add_assoc]
  · rw [next, pc, BitVec.add_assoc]; rfl

theorem Reading.mark810 (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 810#64) :
    let v := Block.at810.out linked u
    Follows linked u (plan810 linked) v ∧ Reading linked s input rows v ∧ Indices u v ∧
      v.mem = u.mem ∧ v.reg 26#5 = u.reg 26#5 ||| 2#64 ∧ v.pc = linkedAddress linked + 814#64 := by
  have run := ready810 r.image pc
  obtain ⟨next, mem, mask⟩ := values810 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at810 linked) mem, ⟨kept810 linked u 23 (by decide),
    kept810 linked u 24 (by decide),
    kept810 linked u 25 (by decide)⟩, mem, mask, ?_⟩
  · rw [trace810, pc]
    rfl
  · rw [next, pc, BitVec.add_assoc]; rfl

end Discv5.ENRDecode.RISCV64
