import ImportedProofs.Secp256k1Sign.WhoEmptySpace
import ImportedProofs.Secp256k1Sign.WhoJourneyFetchX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

def contents (q : Address) : BitVec 8 :=
  if 2097152 ≤ q.toNat then (bytes .linuxNode)[q.toNat - 2097152]!.toBitVec else
  if 2089552 ≤ q.toNat then RequestFind.Image.x86_64[q.toNat - 2089552]!.toBitVec else
  if 2082176 ≤ q.toNat then Model.ByteEqual.Image.x86_64Bytes[q.toNat - 2082176]!.toBitVec else
  if q = 917578 then 48 else Empty.byte q

def blockAt (base : Address) (n : Nat) : List Address :=
  (List.range n).map (fun j => base + BitVec.ofNat 64 j)

def locations : List Address :=
  [393218,393226,393234,524289,524296,917578] ++ blockAt 917576 8 ++
  blockAt 2082176 128 ++ blockAt 2089552 256 ++ blockAt 2097152 608

def ram : Mem := ⟨locations.map fun q => (q,contents q)⟩

def cpu : Cpu := {rip := 2097152,regs := {rsp := 917576,rdi := 393216},mem := ram}

theorem stored (q : Address) (h : q ∈ locations ∨ contents q = 0) :
    ram.read q = contents q := by
  unfold Mem.read ram
  split
  · rename_i p hp
    have same := List.find?_some hp
    have addr : p.1 = q := eq_of_beq same
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
    change x = q at addr
    rw [addr]
  · rename_i hn
    rcases h with h | h
    · exact False.elim ((List.find?_eq_none.mp hn (q,contents q)
        (List.mem_map.mpr ⟨q,h,rfl⟩)) (by simp))
    · exact h.symm

theorem inside {b : Address} {j n : Nat} (hj : j < n) :
    b + BitVec.ofNat 64 j ∈ blockAt b n :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

theorem data (q : Address) (h : q.toNat < 526336) :
    ram.read q = Empty.byte q := by
  have neq : q ≠ 917578 := by intro e; rw [e] at h; contradiction
  have val : contents q = Empty.byte q := by
    unfold contents
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg neq]
  rw [stored q _,val]
  rw [val]
  unfold Empty.byte
  split_ifs <;> first | exact .inr rfl | (left; subst q; simp only [locations,List.mem_append,List.mem_cons]; tauto)

theorem index {b j : Nat} (fit : b+j < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b+j := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

def entered := toLookup .linuxNode cpu

theorem target_ok : canonical (target .linuxNode cpu.rip .findRequest) = true := by decide +kernel

theorem shape :
    entered.rip = 2089552 ∧ RequestFind.X86_64.continuation entered = 2097181 ∧
    entered.regs.rsp = 917512 ∧ entered.regs.rdi = 393216 ∧ entered.regs.rsi = 393368 ∧
    entered.mem = (pushedMemory cpu 6).writeSize .q 917512 2097181 ∧ entered.ms = none := by
  obtain ⟨pc,lr,sp,_,a,b,m,s⟩ := entry_shape .linuxNode cpu rfl target_ok
  exact ⟨pc.trans (by decide +kernel),lr.trans (by decide +kernel),sp.trans (by decide +kernel),
    a,b.trans (by decide +kernel),m,s⟩

end Discv5.OnWhoareyou.X86_64.Example
