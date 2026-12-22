import ImportedProofs.Secp256k1Sign.StepPathRISCV64
import ImportedProofs.Secp256k1Sign.WhoUserPlatformRISCV64
import ImportedProofs.Discv5ReseedRISCV64.LocalStep

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

namespace Example

def input (secret : Bool) : Input :=
  ⟨Vector.replicate 32 0,0,Vector.replicate 32 0,⟨0,(Vector.replicate 32 0).set 0 (if secret then 1 else 0)⟩,8,fun _ => 0,0,24⟩

def contents (secret : Bool) (j : Nat) : BitVec 8 :=
  if 2097152 ≤ j then (bytes .linuxNode)[j-2097152]!.toBitVec else
  if j = 524288 then 8 else
  if j = 589824 ∨ j = 458752 then 24 else
  if j = 917514 then 48 else
  if j = 393224 ∧ secret then 1 else 0

open Discv5.RISCV64.UserRAM
open LeanRV64D

def regs : Vector Addr 32 :=
  (((((((Vector.replicate 32 0).set 1 3145728).set 2 917504).set 10 131072).set 11 393216).set
    12 458752).set 13 524288).set 14 589824

def cpu (secret : Bool) := Discv5.RISCV64.UserRAM.start 2097152 regs (fun q => contents secret q.toNat)

theorem cpu_byte (secret : Bool) (q : Addr) (lo : q.toNat < total) : (cpu secret).mem.read8 q = contents secret q.toNat := by
  simp [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.read8,lo]

theorem text (secret : Bool) (q : Addr) (range : executable q) : ((cpu secret).mem.perm q).x = true := by
  simp only [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.perm,if_pos (show q.toNat < total from range.2)]
  exact decide_eq_true range.1

open Discv5.LogDistance.RISCV64 (encodingAt Encoding)

theorem encoding {m : Memory} {a : Addr} {bs : List (BitVec 8)} {i : Nat} {e : Encoding}
    (h : encodingAt bs i = some e)
    (read : ∀ k < 4, bs[i+k]? = some (m.read8 (a + BitVec.ofNat 64 k))) :
    instructionBits m a = e.fetchResult := by
  have lo := read 0 (by decide)
  rw [Nat.add_zero] at lo
  simp only [encodingAt,read 1 (by decide),lo,read 2 (by decide),read 3 (by decide),
    Option.bind_eq_bind,Option.bind_some] at h
  change (if Functions.isRVC (m.read16 a) then some (Encoding.compressed (m.read16 a)) else
    some (Encoding.base ((m.read8 (a+3#64) ++ m.read8 (a+2#64)) ++ m.read16 a))) = some e at h
  split at h <;> cases h
  · next hit => simp only [instructionBits,hit,if_true, Encoding.fetchResult]
  · next hit =>
    rw [instructionBits, if_neg hit]
    simp only [Encoding.fetchResult,Arm64.Memory.read32,Arm64.Memory.read16]
    rw [BitVec.append_assoc]
    rfl

theorem addr (secret : Bool) (i : Nat) (bound : i < 562) :
    ((cpu secret).pc + BitVec.ofNat 64 i).toNat = 2097152 + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  change (2097152 + i % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem code (secret : Bool) (i : Nat) (bound : i < 562) :
    ((cpu secret).mem.perm ((cpu secret).pc + BitVec.ofNat 64 i)).x = true := by
  apply (text secret)
  unfold executable Discv5.RISCV64.UserRAM.ordinary total
  rw [(addr secret) _ bound]
  omega

theorem byte (secret : Bool) (i : Nat) (bound : i < 562) :
    ((bytes .linuxNode).map UInt8.toBitVec)[i]? =
      some ((cpu secret).mem.read8 ((cpu secret).pc + BitVec.ofNat 64 i)) := by
  have len : (bytes .linuxNode).length = 562 := image_extent _
  rw [(cpu_byte secret) _ (by unfold total;rw [(addr secret) _ bound];omega)]
  have hj : i < (bytes .linuxNode).length := by omega
  rw [(addr secret) i bound,contents,if_pos (by omega),Nat.add_sub_cancel_left,
      List.getElem?_map,List.getElem?_eq_getElem hj,getElem!_pos (bytes .linuxNode) i hj]
  rfl

open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (subExec WrapperFetchPermission)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem instruction (secret : Bool) {site : Site} (atSite : site ∈ sites .linuxNode) :
    let a := (cpu secret).pc + BitVec.ofNat 64 site.offset
    a.toNat % 2 = 0 ∧ WrapperFetchPermission {(cpu secret) with pc := a} ∧
      instructionBits (cpu secret).mem a = site.encoding.fetchResult := by
  have valid : ∀ site ∈ sites .linuxNode, site.offset % 2 = 0 ∧ site.offset + 4 ≤ 562 := by
    decide +kernel
  obtain ⟨even,bound⟩ := valid site atSite
  let a := (cpu secret).pc + BitVec.ofNat 64 site.offset
  have exec : (cpu secret).mem.canExec a 4 = true := by
    apply (allPerm_true_iff (cpu secret).mem (·.x) a 4).mpr
    intro i hi
    unfold a
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (code secret) _ (by omega)
  refine ⟨?_,⟨fun _ => exec,?_,?_⟩,?_⟩
  · rw [(addr secret) _ (by omega)]
    omega
  · intro _
    change (cpu secret).mem.canExec a 2 = true
    simpa using subExec (cpu secret).mem a exec 0 (by decide)
  · intro _ _
    exact subExec (cpu secret).mem a exec 2 (by decide)
  · apply encoding (encoding_at atSite)
    intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (byte secret) _ (by omega)

theorem installed (secret : Bool) : Installed .linuxNode 2097152 (cpu secret) := by
  constructor
  · intro j hj
    exact (code secret) j hj
  · exact fun _ member => (instruction secret) member

end Example

end Discv5.Step.RISCV64
