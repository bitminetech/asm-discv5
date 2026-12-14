import RlpProofs.DecoderComplete
import RlpProofs.DecoderRecords

namespace Discv5.RLPDecode

open Rlp.Reference
open EthLib.Serialization.Rlp (Item decode)

inductive Site where
  | enr
  | message
  deriving DecidableEq

/-- The ENR limit applies to the received ByteList. Message decoding starts
after the type byte, with its own scratch ByteList and record table. -/
def Site.maxPayload : Site → Nat
  | .enr => 300
  | .message => 1279

def Site.itemsSize : Site → Nat
  | .enr => 24 + 32 * 300
  | .message => 24 + 32 * 1280

def Site.admits (site : Site) (bytes : ByteArray) : Prop :=
  0 < bytes.size ∧ bytes.size ≤ site.maxPayload

theorem enough {site : Site} {bytes : ByteArray} (admitted : site.admits bytes) :
    24 + 32 * bytes.size ≤ site.itemsSize := by
  cases site <;> simp only [Site.admits, Site.maxPayload, Site.itemsSize] at * <;> omega

/-- Preserve the ABI's precise first-fault statuses and canonical offsets.
No decoder refusal is replaced by an EthLib error code. -/
def reference (site : Site) (bytes : ByteArray) : Result (Array Record) :=
  rlp_decode bytes site.itemsSize

theorem no_capacity_failure {site : Site} {bytes : ByteArray} (admitted : site.admits bytes) :
    reference site bytes ≠ .error .bufferTooSmall :=
  decode_sufficient bytes site.itemsSize (enough admitted)

theorem canonical_table {site : Site} {bytes : ByteArray} {records : Array Record}
    (decoded : reference site bytes = .ok records) :
    WellFormed records bytes ∧ decode bytes = .ok (itemAt records bytes 0) :=
  DecoderRecords.result decoded

theorem accepts_ethlib {site : Site} {bytes : ByteArray} (admitted : site.admits bytes) :
    (∃ records, reference site bytes = .ok records) ↔ (∃ value : Item, decode bytes = .ok value) :=
  decode_acceptance_iff bytes site.itemsSize (enough admitted)

private theorem scan_ne_ok_status (input : ByteArray) (cap pos limit : Nat)
    (bound : limit ≤ input.size) (openLists : List (Frame input.size)) (rows : Array Record) :
    scan input cap pos limit bound openLists rows ≠ .error .ok := by
  rw [scan.eq_def]
  split
  next here =>
    cases parsed : readHeader input pos limit here bound openLists.isEmpty with
    | error failure => cases failure <;> simp [HeaderError.status]
    | ok head =>
      simp only
      split
      · simp
      · split
        · exact scan_ne_ok_status _ _ _ _ _ _ _
        · exact scan_ne_ok_status _ _ _ _ _ _ _
  next =>
    cases openLists with
    | nil => simp
    | cons frame rest => exact scan_ne_ok_status _ _ _ _ _ _ _
termination_by (input.size - pos, openLists.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp
    | apply Prod.Lex.left; have := head.progress; have := head.inside; omega
    | apply Prod.Lex.left; have := head.listProgress (by assumption); have := head.inside; omega

theorem ne_ok_status (site : Site) (bytes : ByteArray) :
    reference site bytes ≠ .error .ok := by
  unfold reference rlp_decode
  split
  · simp
  · exact scan_ne_ok_status _ _ _ _ _ _ _

end Discv5.RLPDecode
