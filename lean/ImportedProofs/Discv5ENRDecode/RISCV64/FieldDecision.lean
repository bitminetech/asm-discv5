import ImportedProofs.Discv5ENRDecode.RISCV64.IdentityGate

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

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {value : Record} {a : Addr} {p q : Plan} {t : CPU} {i : Nat}


inductive Action
  | ignore | reject | identity | ipv4 | ipv6 | port (slot : Nat) (mask : Addr) | secp
  deriving DecidableEq

def Action.pc (linked : LinkedImage) : Action → Addr
  | .ignore => linkedAddress linked + 814#64
  | .reject => linkedAddress linked + 1004#64
  | .identity => linkedAddress linked + 492#64
  | .ipv4 => linkedAddress linked + 512#64
  | .ipv6 => linkedAddress linked + 634#64
  | .port slot _ => if slot = 88 then linkedAddress linked + 594#64 else linkedAddress linked + 726#64
  | .secp => linkedAddress linked + 796#64

def byteAction (input : ByteList) (name : ByteArray) (value : Record) : Action :=
  if name = KEY_ID then (if validIdentity input.bytes value then .identity else .reject) else
  if name = KEY_IP then (if value.length = 4 then .ipv4 else .ignore) else
  if name = KEY_UDP then (if canonicalPort input.bytes value then .port 88 2 else .ignore) else
  if name = KEY_IP6 then (if value.length = 16 then .ipv6 else .ignore) else
  if name = KEY_UDP6 then (if canonicalPort input.bytes value then .port 112 8 else .ignore) else
  if name = keySecp256k1 then (if value.length = 33 then .secp else .reject) else
  .ignore

def decidePlan (linked : LinkedImage) (s : CPU) (input : ByteList) (name : ByteArray) (value : Record) : Plan :=
  if name = KEY_ID then identityPlan linked s input value else
  if name = KEY_IP then plan506 linked else
  if name = KEY_UDP then portPlan576 linked s input value else
  if name = KEY_IP6 then plan628 linked else
  if name = KEY_UDP6 then portPlan708 linked s input value else
  if name = keySecp256k1 then plan788 linked else
  ⟨0, []⟩

theorem FieldAt.decide_field (f : FieldAt linked s u input key value)
    (name : ByteArray) (pc : u.pc = fieldTarget linked name) :
    ∃ v, Selected linked u (decidePlan linked s input name value) v ∧
      v.pc = Action.pc linked (byteAction input name value) := by
  unfold fieldTarget nineDest at pc
  unfold decidePlan byteAction
  by_cases h0 : name = KEY_ID
  · rw [if_pos h0] at pc
    rw [if_pos h0, if_pos h0]
    obtain ⟨_, run, next⟩ := f.checkIdentity pc
    refine ⟨_, run, next.trans ?_⟩
    by_cases ok : validIdentity input.bytes value <;> simp only [ok, if_true, if_false] <;> rfl
  rw [if_neg h0] at pc
  rw [if_neg h0, if_neg h0]
  by_cases h1 : name = KEY_IP
  · rw [if_pos h1] at pc
    rw [if_pos h1, if_pos h1]
    obtain ⟨run, next⟩ := f.test506 pc
    refine ⟨_, run, next.trans ?_⟩
    by_cases ok : value.length = 4 <;> simp only [ok, if_true, if_false] <;> rfl
  rw [if_neg h1] at pc
  rw [if_neg h1, if_neg h1]
  by_cases h2 : name = KEY_UDP
  · rw [if_pos h2] at pc
    rw [if_pos h2, if_pos h2]
    obtain ⟨_, run, next⟩ := f.port576 pc
    refine ⟨_, run, next.trans ?_⟩
    by_cases ok : canonicalPort input.bytes value <;> simp only [ok, if_true, if_false] <;> rfl
  rw [if_neg h2] at pc
  rw [if_neg h2, if_neg h2]
  by_cases h3 : name = KEY_IP6
  · rw [if_pos h3] at pc
    rw [if_pos h3, if_pos h3]
    obtain ⟨run, next⟩ := f.test628 pc
    refine ⟨_, run, next.trans ?_⟩
    by_cases ok : value.length = 16 <;> simp only [ok, if_true, if_false] <;> rfl
  rw [if_neg h3] at pc
  rw [if_neg h3, if_neg h3]
  by_cases h4 : name = KEY_UDP6
  · rw [if_pos h4] at pc
    rw [if_pos h4, if_pos h4]
    obtain ⟨_, run, next⟩ := f.port708 pc
    refine ⟨_, run, next.trans ?_⟩
    by_cases ok : canonicalPort input.bytes value <;> simp only [ok, if_true, if_false] <;> rfl
  rw [if_neg h4] at pc
  rw [if_neg h4, if_neg h4]
  by_cases h5 : name = keySecp256k1
  · rw [if_pos h5] at pc
    rw [if_pos h5, if_pos h5]
    obtain ⟨run, next⟩ := f.test788 pc
    refine ⟨_, run, next.trans ?_⟩
    by_cases ok : value.length = 33 <;> simp only [ok, if_true, if_false] <;> rfl
  rw [if_neg h5] at pc
  rw [if_neg h5, if_neg h5]
  exact ⟨_, Selected.stay f.image, pc⟩

end Discv5.ENRDecode.RISCV64
