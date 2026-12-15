import ImportedProofs.Discv5ENRDecode.RISCV64.ScanGate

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

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

variable {prev : Option Record} {flags : Addr}

structure ReadyPair (linked : LinkedImage) (s u : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) (flags : Addr) (key : Record) : Prop where
  pc : u.pc = linkedAddress linked + 334#64
  index : u.reg 23#5 = BitVec.ofNat 64 i
  mask : u.reg 26#5 = flags
  prev : Previous s u input key
  args : PairArgs s u input key n (i+1)
  room : n < 128
  present : i+1 < rows.size

def preparePlan (linked : LinkedImage) (s : CPU) (n : Nat) :=
  if n < 128 then plan314 linked s +++ plan326 linked else plan314 linked s

theorem ScanState.prepare (state : ScanState linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (perm : SamePermission s u)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (pc : u.pc = linkedAddress linked + 314#64) (idx : u.reg 23#5 = BitVec.ofNat 64 i)
    (count : u.reg 25#5 = BitVec.ofNat 64 n) (mask : u.reg 26#5 = flags)
    (hi : i < rows.size) (small : n ≤ 128) (args : KeyArguments s u input (recordAt rows i))
    (fit : (recordAt rows i).offset + (recordAt rows i).length ≤ input.bytes.size) :
    ∃ v, Follows linked u (preparePlan linked s n) v ∧ ScanState linked s input rows v ∧
      v.mem = savedLength s u.mem (recordAt rows i) ∧
      ((¬(n < 128 ∧ i+1 < rows.size) ∧ v.pc = linkedAddress linked + 1004#64) ∨
        ReadyPair linked s v input rows i n flags (recordAt rows i)) := by
  obtain ⟨first, reading, mem, ptr, branch⟩ := state.reading.pair_limit b enough perm pc count small args
  have here := state.cache b reading mem
  by_cases room : n < 128
  · rw [if_pos room] at branch
    rw [preparePlan, if_pos room]
    have atIndex := (kept314 linked u 23#5 (by decide) (by decide)).trans idx
    obtain ⟨last, final, same, pos, there⟩ := reading.value_test branch atIndex hi
    have saved := same.trans mem
    refine ⟨_, first.thenPath last, here.same final same, saved, ?_⟩
    by_cases later : i + 1 < rows.size
    · rw [if_pos later] at there
      refine .inr ⟨there, (kept326 linked _ 23 (by decide)).trans atIndex,
        (kept326 linked _ 26 (by decide)).trans ((kept314 linked u 26 (by decide) (by decide)).trans mask),
        ⟨(kept326 linked _ 24 (by decide)).trans ptr, b.key_live parsed later, ?_, fit⟩,
        ⟨(kept326 linked _ 25 (by decide)).trans ((kept314 linked u 25 (by decide) (by decide)).trans count),
          pos, ⟨(kept326 linked _ 30 (by decide)).trans ((kept314 linked u 30 (by decide) (by decide)).trans args.ptr),
          (kept326 linked _ 31 (by decide)).trans ((kept314 linked u 31 (by decide) (by decide)).trans args.width)⟩⟩,
        room, later⟩
      rw [saved, savedLength, read64_write64]
    · exact .inl ⟨fun h => later h.2, there.trans (if_neg later)⟩
  · rw [preparePlan, if_neg room]
    exact ⟨_, first, here, mem, .inl ⟨fun h => room h.1, branch.trans (if_neg room)⟩⟩

end Discv5.ENRDecode.RISCV64
