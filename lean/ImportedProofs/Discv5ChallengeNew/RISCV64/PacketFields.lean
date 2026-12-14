import ImportedProofs.Discv5ChallengeNew.RISCV64.FirstDraw

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}

variable {u : CPU} {limit : Nat}

structure WithProtocol (s t : CPU) : Prop extends WithIV s t where
  protocol : BytesAt t.mem (cell s 88) Image.protocol

theorem WithProtocol.lift (data : WithProtocol s t) (keep : Retains s t u limit)
    (fit : 94 ≤ limit) : WithProtocol s u :=
  ⟨data.toWithIV.lift keep (by omega), keep.sectionBytes fit data.protocol⟩

structure WithFixed (s t : CPU) : Prop extends WithProtocol s t where
  fixed : BytesAt t.mem (cell s 94) [0#8, 1#8, 1#8]

theorem WithFixed.lift (data : WithFixed s t) (keep : Retains s t u limit)
    (fit : 97 ≤ limit) : WithFixed s u :=
  ⟨data.toWithProtocol.lift keep (by omega), keep.sectionBytes fit data.fixed⟩

structure WithNonce (s t : CPU) : Prop extends WithFixed s t where
  nonce : BytesAt t.mem (cell s 97) (nonceBytes (cpuInput s))

theorem WithNonce.lift (data : WithNonce s t) (keep : Retains s t u limit)
    (fit : 109 ≤ limit) : WithNonce s u :=
  ⟨data.toWithFixed.lift keep (by omega), keep.sectionBytes (by simpa [nonceBytes] using fit) data.nonce⟩

structure WithSize (s t : CPU) : Prop extends WithNonce s t where
  size : BytesAt t.mem (cell s 109) [0#8, 24#8]

theorem WithSize.lift (data : WithSize s t) (keep : Retains s t u limit)
    (fit : 111 ≤ limit) : WithSize s u :=
  ⟨data.toWithNonce.lift keep (by omega), keep.sectionBytes fit data.size⟩

structure WithIDNonce (s t : CPU) : Prop extends WithSize s t where
  idNonce : BytesAt t.mem (cell s 111) (drawBytes (cpuInput s).randomKey ((cpuInput s).randomCounter + 1#64))

theorem WithIDNonce.lift (data : WithIDNonce s t) (keep : Retains s t u limit)
    (fit : 127 ≤ limit) : WithIDNonce s u :=
  ⟨data.toWithSize.lift keep (by omega), keep.sectionBytes (by simpa [drawBytes] using fit) data.idNonce⟩

theorem protocol_bytes (entry : Entry layout ordinary p linked s initial)
    (result : FieldResult linked s t u .protocol) :
    BytesAt u.mem (cell s 88) Image.protocol := by
  intro i h
  rw [cell_at]
  exact (result.bytes i h).trans (entry.constant ⟨i, h⟩)

theorem nonce_bytes (result : FieldResult linked s t u .nonce) :
    BytesAt u.mem (cell s 97) (nonceBytes (cpuInput s)) := by
  intro i h
  have bound : i < 12 := by simpa [nonceBytes] using h
  rw [cell_at, nonceBytes_get s bound]
  exact result.bytes i bound

structure SlotResult (s t : CPU) : Prop extends Stamped s t where
  packet : BytesAt t.mem (cell s 72) (reference (cpuInput s)).clear
  count : t.mem.read64 (cpuRoot s + 144#64) = (reference (cpuInput s)).randomCounter

theorem complete_slot (fields : WithIDNonce s t)
    (sequence : BytesAt t.mem (cell s 127) (Discv5.StoreBE.ethlibEncode (knownSequence (cpuInput s)) 8))
    (count : t.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter + 2#64) :
    SlotResult s t :=
  ⟨fields.toStamped, packet_from_sections (s := s) (t := t) (cpuInput s) fields.iv fields.protocol
    fields.fixed fields.nonce fields.size fields.idNonce sequence, count⟩

end Discv5.ChallengeNew.RISCV64
