import ImportedProofs.Discv5ENRDecode.X86ObservedPath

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

open Discv5.Hash.X86_64 (allEvents)
variable {left right : List Observation}

theorem hash_safe (grant : ScopedAuthority outer a) {p : Val}
    (run : HashRun p sha keccak sw kw a t u n ops) :
    Safe outer ((allEvents p sha keccak t n ops).map Observation.scalar) := by
  intro op member
  obtain ⟨event, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨read, write, lifetime, protection⟩ := run.accesses event hit
  exact ⟨fun q touch => grant.read _ (run.entry.readable q (read q touch)),
    fun q touch => grant.write _ (run.entry.writable q (write q touch)), lifetime, protection⟩

structure DecoderGrants (outer : BorrowScope) (a pointAuth verifyAuth : Authority) : Prop where
  caller : ScopedAuthority outer a
  point : ScopedAuthority outer pointAuth
  verify : ScopedAuthority outer verifyAuth

theorem Execution.safe (g : DecoderGrants outer a pointAuth verifyAuth)
    (path : Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t left u) :
    Safe outer left := by
  induction path with
  | parent run => exact linked_safe g.caller run
  | clear run => exact (linked_safe g.caller run.replay).append (clear_safe g.caller run)
  | parse run => exact (linked_safe g.caller run.replay).append (rlp_safe g.caller run.safe)
  | load _ run => exact (linked_safe g.caller run.call).append (load_safe g.caller run)
  | copy run => exact (linked_safe g.caller run.call).append (copy_safe g.caller run)
  | header run => exact (linked_safe g.caller run.call).append (header_safe g.caller run)
  | hash run => exact (linked_safe g.caller run.call).append (hash_safe g.caller run.run)
  | point run =>
    rw [List.map_append]
    exact (linked_safe g.caller (run.setup.append run.call)).append (linked_safe g.point run.execution.path)
  | verify run =>
    rw [List.map_append]
    exact (linked_safe g.caller (run.setup.append run.call)).append (linked_safe g.verify run.run.path)
  | trans _ _ first last => exact first.append last

theorem Safe.raceFree (safe : Safe outer left) (env : Crypto.X86_64.Environment outer) :
    ∀ e ∈ left, ∀ tick cpu, ¬DataRace e.access (env.event tick cpu) := by
  intro e member tick cpu
  exact Crypto.Baseline.borrow_accesses_race_free _ _ _ (safe e member) (env.permitted tick cpu)

end Discv5.ENRDecode.X86_64
