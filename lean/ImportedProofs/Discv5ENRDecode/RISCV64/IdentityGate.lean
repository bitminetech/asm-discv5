import ImportedProofs.Discv5ENRDecode.RISCV64.PortGate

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


def validIdentity (wire : ByteArray) (value : Record) : Prop :=
  value.length = 2 ∧ wireRowBytes wire value = schemeV4

instance (wire : ByteArray) (value : Record) : Decidable (validIdentity wire value) := by
  unfold validIdentity
  infer_instance

def identityPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (value : Record) : Plan :=
  if value.length = 2 then plan466 linked +++ plan472 linked (payloadStart s input value)
  else plan466 linked

theorem FieldAt.checkIdentity (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 466#64) :
    ∃ v, Selected linked u (identityPlan linked s input value) v ∧
      v.pc = if validIdentity input.bytes value then linkedAddress linked + 492#64
        else linkedAddress linked + 1004#64 := by
  obtain ⟨first, next⟩ := f.test466 pc
  by_cases w : value.length = 2
  · rw [if_pos w] at next
    obtain ⟨second, _, last⟩ := (f.keep first).name472 next w
    rw [identityPlan, if_pos w]
    exact ⟨_, first.join second, by simpa [validIdentity, w] using last⟩
  · rw [identityPlan, if_neg w]
    exact ⟨_, first, by simpa [validIdentity, w] using next⟩

theorem Selected.stay (image : Resident linked u) : Selected linked u ⟨0, []⟩ u :=
  ⟨⟨[], .nil _, rfl, rfl⟩, image, rfl, fun _ _ _ _ _ => rfl⟩

end Discv5.ENRDecode.RISCV64
