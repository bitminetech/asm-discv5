import ImportedProofs.Discv5ENRDecode.X86Observation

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

open Crypto.X86_64 (Event platformState)
variable {ops : List Event}

open Crypto.Baseline (BorrowScope AccessEvent CallAccess DataRace)
open Crypto.X86_64 (ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {outer : BorrowScope} {e : Edge}

theorem clear_safe (grant : ScopedAuthority outer a)
    (run : Cleared base layout a s t events) : Safe outer (events.map Observation.clear) := by
  intro op member
  obtain ⟨event, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨exec, read, write⟩ := run.granted event hit
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨i, hi, rfl⟩ | ⟨addr, width, eq, i, hi, rfl⟩)
    · exact grant.exec _ (exec i hi).2
    · exact grant.read _ ((read addr width eq).2.2 i hi).2
  · exact fun p eq => grant.write p (write _ eq).2

theorem copy_safe {src dst : Val} {copy : List Discv5.Copy.X86_64.Observation}
    (grant : ScopedAuthority outer a)
    (run : Copied base layout a e t u src dst n copy) : Safe outer (copy.map Observation.copy) := by
  intro op member
  obtain ⟨event, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨exec, read, write⟩ := run.granted event hit
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨i, hi, rfl⟩ | ⟨addr, width, eq, i, hi, rfl⟩)
    · exact grant.exec _ (exec i hi).2
    · exact grant.read _ (read addr width eq i hi).2
  · exact fun p eq => grant.write p (write _ eq).2

theorem header_safe {obs : List Discv5.RLPHeader.X86_64.Access}
    (grant : ScopedAuthority outer a)
    (run : HeaderRun base layout a s t u wire rows obs) : Safe outer (obs.map Observation.header) := by
  intro op member
  obtain ⟨event, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, exec, read, write⟩ := run.grants event hit
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨i, hi, rfl⟩ | ⟨addr, eq, i, hi, rfl⟩)
    · exact grant.exec _ (exec i hi).2
    · exact grant.read _ ((read addr eq).2 i hi).2
  · rintro p ⟨byte, eq⟩
    exact grant.write p (write _ byte eq).2

theorem rlp_safe {call : Rlp.Layout.Call} {place : Rlp.Baseline.Placement} {priorWrites : List Val}
    (grant : ScopedAuthority outer a)
    (safe : Rlp.Baseline.SafeTrace call place a priorWrites trace) : Safe outer (trace.map Observation.parse) := by
  induction trace generalizing priorWrites with
  | nil => intro _ h; contradiction
  | cons event tail ih =>
    rw [Rlp.Baseline.SafeTrace] at safe
    obtain ⟨_, exec, read, write, _, rest⟩ := safe
    intro op member
    rcases List.mem_cons.mp member with rfl | member
    · refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
      · intro p h
        exact Or.elim h (fun code => grant.exec _ (exec _ code).2) (fun data => grant.read _ (read _ data).1)
      · exact fun p h => grant.write _ (write p h).1
    · exact ih rest op member

end Discv5.ENRDecode.X86_64
