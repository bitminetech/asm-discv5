import ImportedProofs.Secp256k1Sign.DatagramEmptyImageX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

def buffers : Buffers := ⟨0x60000,0x10000,0x70000,0x90000⟩

def input : Input := ⟨Vector.replicate 32 0,⟨0,6,Vector.replicate 16 0⟩,ByteArray.empty⟩

def contents (q : Address) : BitVec 8 :=
  let n := q.toNat
  if n < 1048576 then
    if q = 0x6000a then 1 else if q = 0x90018 then 6 else if q = 0xe004a then 48 else 0
  else if 0x236280 + 6328 ≤ n then literals[n - (0x236280 + 6328)]!.toBitVec
  else if 0x236280 ≤ n then
    let k := table (n-0x236280)
    (k.bytes.flatMap Array.toList)[n-0x236280-k.offset]!.toBitVec
  else if 0x234390 ≤ n then (bytes .linuxNode)[n-0x234390]!.toBitVec
  else if 0x2314f0 ≤ n then PacketDecode.X86_64.protocolBytes[n-0x2314f0]!.toBitVec
  else if 0x230e50 ≤ n then (PacketDecode.X86_64.image decoder.calls)[n-0x230e50]!.toBitVec
  else if 0x2304a0 ≤ n then LoadBE.X86_64.byteImage[n-0x2304a0]!.toBitVec
  else Copy.Image.x86_64[n-0x230410]!.toBitVec

def locations : List Address :=
  [0x6000a,0x90018,0xe004a] ++ (List.range 0x8000).map fun j => 0x230000 + BitVec.ofNat 64 j

def ram : Mem := ⟨locations.map fun q => (q,contents q)⟩

def cpu : Cpu := {rip := 0x234390,regs := {rsp := 0xe0048,rdi := 0x60000,rsi := 0x90000},mem := ram}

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


theorem index {b j : Nat} (fit : b+j < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b+j := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem stored_low {q : Address} (h : q.toNat < 1048576) : ram.read q = contents q := by
  apply stored
  by_cases h₁ : q = 0x6000a
  · exact Or.inl (List.mem_append.mpr (.inl (by simp [h₁])))
  by_cases h₂ : q = 0x90018
  · exact Or.inl (List.mem_append.mpr (.inl (by simp [h₂])))
  by_cases h₃ : q = 0xe004a
  · exact Or.inl (List.mem_append.mpr (.inl (by simp [h₃])))
  exact Or.inr (by simp only [contents,if_pos h,if_neg h₁,if_neg h₂,if_neg h₃])

theorem valid : input.Valid :=
  ⟨Or.inr rfl,by decide +kernel⟩

theorem empty : reference input = none := by decide +kernel

theorem source_low {q : Address} (hit : source buffers input q) : q.toNat ≤ 0x90038 ∧
    (q.toNat < 0x60000 ∨ 0x70000 ≤ q.toNat) := by
  rcases hit with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · change j < 56 at hj
    have addr := index (b := 0x90000) (j := j) (by omega)
    change (buffers.event + BitVec.ofNat 64 j).toNat = _ at addr
    rw [addr]
    omega
  · have addr := index (b := 0x10048) (j := j) (by omega)
    change (buffers.state + 72 + BitVec.ofNat 64 j).toNat = _ at addr
    rw [addr]
    omega

theorem space : CopySpace buffers input id := by
  have loc (j : Nat) (hj : j < 65536) :
      (buffers.scratch + BitVec.ofNat 64 j).toNat = 0x60000 + j :=
    index (b := 0x60000) (j := j) (by omega)
  constructor
  · intro q hit j hj eq
    have h := (source_low hit).2
    change q = buffers.scratch + BitVec.ofNat 64 j at eq
    rw [eq,loc j hj] at h
    omega
  · intro x hx y hy eq
    have h := congrArg BitVec.toNat eq
    simp only [id,loc x hx,loc y hy] at h
    omega

end Discv5.OnDatagram.X86_64.Example
