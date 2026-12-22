import ImportedProofs.Secp256k1Sign.StepPathX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

namespace Example

def input (secret : Bool) : Input :=
  ⟨Vector.replicate 32 0,0,Vector.replicate 32 0,⟨0,(Vector.replicate 32 0).set 0 (if secret then 1 else 0)⟩,8,fun _ => 0,0,24⟩

def contents (secret : Bool) (j : Nat) : BitVec 8 :=
  if 2097152 ≤ j then (bytes .linuxNode)[j-2097152]!.toBitVec else
  if j = 524288 then 8 else
  if j = 589824 ∨ j = 458752 then 24 else
  if j = 917514 then 48 else
  if j = 393224 ∧ secret then 1 else 0

open Discv5.Baseline (Address)
def auth : Crypto.Baseline.Authority where
  readable q := q.toNat < 4194304
  writable q := q.toNat < 1048576
  executable q := 1048576 ≤ q.toNat ∧ q.toNat < 4194304

def blockAt (base : Address) (n : Nat) : List Address :=
  (List.range n).map (fun j => base + BitVec.ofNat 64 j)

def locations : List Address :=
  blockAt 524288 8 ++ blockAt 589824 8 ++ blockAt 458752 8 ++
  blockAt 917512 8 ++ blockAt 393224 8 ++ blockAt 2097152 725

def ram (secret : Bool) : Mem := ⟨locations.map fun q => (q,contents secret q.toNat)⟩

def cpu (secret : Bool) : Cpu :=
  {rip := 2097152,regs := {rsp := 917512,rdi := 131072,rsi := 393216,rdx := 458752,rcx := 524288,r8 := 589824},mem := (ram secret)}

theorem location {b i : Nat} (fit : b + i < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat = b + i := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem position (j : Nat) (h : j < 725) :
    ((2097152 : Word) + BitVec.ofNat 64 j).toNat = 2097152 + j :=
  location (b := 2097152) (i := j) (by omega)

theorem stored (secret : Bool) (q : Address) (h : q ∈ locations ∨ contents secret q.toNat = 0) :
    (ram secret).read q = contents secret q.toNat := by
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
    · exact False.elim ((List.find?_eq_none.mp hn (q,contents secret q.toNat)
        (List.mem_map.mpr ⟨q,h,rfl⟩)) (by simp))
    · exact h.symm

theorem inside {b : Address} {j n : Nat} (hj : j < n) :
    b + BitVec.ofNat 64 j ∈ blockAt b n :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

theorem canonical_low (q : Address) (h : q.toNat < 2^47) : canonical q = true := by
  have z : q >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  rw [canonical,z]
  decide

theorem loaded (secret : Bool) : Installed .linuxNode auth.executable 2097152 (cpu secret) := by
  constructor
  · decide +kernel
  · intro j hj
    have bound : j < 725 := by rwa [image_extent] at hj
    change (ram secret).read _ = _
    rw [(stored secret) _ (.inl (List.mem_append_right _ (inside (b := 2097152) bound))),contents,
      position j bound,if_pos (by omega),Nat.add_sub_cancel_left]
  · intro j hj
    have bound : j < 725 := by rwa [image_extent] at hj
    have pos := position j bound
    exact ⟨canonical_low _ (by rw [pos];omega),by change 1048576 ≤ _ ∧ _ < 4194304;rw [pos];omega⟩

end Example

end Discv5.Step.X86_64
