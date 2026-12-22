import ImportedProofs.Secp256k1Sign.StepPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

namespace Example

def input (secret : Bool) : Input :=
  ⟨Vector.replicate 32 0,0,Vector.replicate 32 0,⟨0,(Vector.replicate 32 0).set 0 (if secret then 1 else 0)⟩,8,fun _ => 0,0,24⟩

def contents (secret : Bool) (prog : Program) (j : Nat) : BitVec 8 :=
  if 2097152 ≤ j then prog.code[j-2097152]! else
  if j = 524288 then 8 else
  if j = 589824 ∨ j = 458752 then 24 else
  if j = 917514 then 48 else
  if j = 393224 ∧ secret then 1 else 0

def ram (secret : Bool) (prog : Program) : Memory :=
  ⟨fun q => some (some (if 1048576 ≤ q.toNat then Perm.rx else
    ⟨true,true,false,false,true⟩),contents secret prog q.toNat)⟩

def cpu (secret : Bool) : State :=
  (((((({pc := 2097152, sp := 917504, mem := ram secret (image .linuxNode 2097152)} : State).writeReg64 .x0 131072).writeReg64
    .x1 393216).writeReg64 .x2 458752).writeReg64 .x3 524288).writeReg64 .x4 589824).writeReg64
    .lr 3145728

theorem install (secret : Bool) (prog : Program) (entry : prog.base = 2097152) (size : prog.code.length = 708) :
    prog.CodeLoaded (ram secret prog) := by
  apply codeLoaded_iff.mpr
  rw [entry]
  refine ⟨by decide,by rw [size]; decide,?_⟩
  intro j hj
  have n : j < 708 := by omega
  let q := (2097152 : Word) + BitVec.ofNat 64 j
  have loc : q.toNat = 2097152 + j := by
    change (BitVec.ofNat 64 2097152 + BitVec.ofNat 64 j).toNat = _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change contents secret prog q.toNat = _ ∧
    some (if 1048576 ≤ q.toNat then Perm.rx else ⟨true,true,false,false,true⟩).rwx = some Perm.rx ∧
    (if 1048576 ≤ q.toNat then Perm.rx else ⟨true,true,false,false,true⟩).lazyFree = false
  rw [loc]
  refine ⟨?_,?_,?_⟩
  · rw [contents,if_pos (by omega),Nat.add_sub_cancel_left]
    exact getElem!_pos prog.code j hj
  · rw [if_pos (by omega)]; rfl
  · rw [if_pos (by omega)]; rfl

theorem loaded (secret : Bool) : (image .linuxNode 2097152).CodeLoaded (cpu secret).mem :=
  install secret _ rfl (by decide +kernel)

end Example

end Discv5.Step.ARM64
