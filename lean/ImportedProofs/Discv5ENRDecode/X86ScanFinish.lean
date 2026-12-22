import ImportedProofs.Discv5ENRDecode.X86DecoderPath

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

variable {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}
  {sha keccak : Val} {sw kw : UInt32} {pointAuth verifyAuth : Authority}
  {z : Cpu} {capacity : Nat}

theorem DecoderContext.finish (d : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (enough : 10240 ≤ scratchCapacity s)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows)
    (state : ScanState s t a off wire rows)
    (img : AuthImages base layout sha keccak sw kw s verifyAuth t)
    (pc : t.rip = base + 929#64)
    (empty : Blank s m) (res : ScanResult s t off wire rows m record point) :
    ∃ out, DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t out (authenticationBudget + 16) ∧ Finished s out wire := by
  obtain ⟨u, auth, stable, frame, result⟩ :=
    res.authenticate state d.scan img pc d.auth parsed shape enough
  have image := (stable.scan d.scan img.caller).parent
  have gate := d.scan.mapping.toEntryRights
  rcases result with ⟨dest, bad⟩ | ⟨dest, bytes, good, publication⟩
  · obtain ⟨_, out, tail, rejectEq, returned, status, _⟩ := gate.reject dest frame image
    exact ⟨out, .trans (.auth auth) (.parent tail), .invalid returned status enough bad⟩
  · obtain ⟨_, out, tail, acceptEq, returned, status, mem⟩ := gate.accept dest frame image
    refine ⟨out, .trans (.auth auth) (.parent tail), ⟨_, returned⟩, ?_, ?_,
      fun short => False.elim (Nat.not_lt.mpr enough short)⟩
    · rw [good]; exact status
    · intro c checked
      rw [good] at checked
      cases checked
      rw [mem]
      exact publication.publish res d.scan.mapping.toCountRights d.scan.output empty state
        d.scan.small parsed shape good

theorem DecoderContext.from_sequence (d : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (enough : 10240 ≤ scratchCapacity s)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows)
    (ready : SequenceReady s t a off wire rows) (pc : t.rip = base + 256#64)
    (fixed : Stable a s t) (empty : Blank s (scanMemory s t.mem t.regs.rax)) :
    ∃ out, DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t out scanBudget ∧ Finished s out wire := by
  have img := fixed.images d.scan d.auth d.images
  obtain ⟨u, scan, state, branch⟩ := ready.result d.scan img.caller pc parsed shape enough
  have holds : Stable a t u := scan.keeps_unwritable
  have next := holds.images d.scan d.auth img
  rcases branch with ⟨bad, dest⟩ | ⟨dest, record, point, result⟩
  · obtain ⟨_, out, tail, rejectEq, returned, status, _⟩ :=
      d.scan.mapping.toEntryRights.reject dest state.frame next.caller.parent
    exact ⟨out, .trans (.scan scan) (.relax (.parent tail) (by omega)), .invalid returned status enough bad⟩
  · obtain ⟨out, tail, done⟩ := d.finish enough parsed shape state next dest empty result
    exact ⟨out, .trans (.scan scan) tail, done⟩

end Discv5.ENRDecode.X86_64
