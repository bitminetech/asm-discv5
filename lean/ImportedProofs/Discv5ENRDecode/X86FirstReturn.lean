import ImportedProofs.Discv5ENRDecode.X86HashPC
import ImportedProofs.Discv5ENRDecode.X86MemoryFrame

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

variable {stop : Val}

def BeforeReturn (stop : Val) (obs : List Observation) := ∀ e ∈ obs, e.pc ≠ stop

theorem BeforeReturn.append (first : BeforeReturn stop left) (last : BeforeReturn stop right) :
    BeforeReturn stop (left ++ right) :=
  fun op seen => (List.mem_append.mp seen).elim (first op) (last op)

theorem AvoidsPC.before (h : AvoidsPC stop ops) :
    BeforeReturn stop (ops.map Observation.scalar) := by
  intro op seen
  obtain ⟨event, mem, rfl⟩ := List.mem_map.mp seen
  exact h event mem

theorem parse_before {call : Rlp.Layout.Call} {place : Rlp.Baseline.Placement} {prior : List Val}
    (outside : ¬a.executable stop)
    (safe : Rlp.Baseline.SafeTrace call place a prior trace) :
    BeforeReturn stop (trace.map Observation.parse) := by
  induction trace generalizing prior with
  | nil => intro _ seen; contradiction
  | cons event tail ih =>
    rw [Rlp.Baseline.SafeTrace] at safe
    obtain ⟨fetched, exec, _, _, _, rest⟩ := safe
    intro op seen
    rcases List.mem_cons.mp seen with rfl | later
    · change event.pc ≠ stop
      exact fun eq => outside (eq ▸ (exec _ fetched).2)
    · exact ih rest op later

open Discv5.LoadBE.X86_64 (instructionSites)

theorem Execution.first (apart : ExternalPC base layout a sha keccak stop)
    (run : Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t left u) : BeforeReturn stop left := by
  induction run with
  | parent run => exact (apart.wrapper.avoids run).before
  | clear run =>
    refine (apart.wrapper.avoids run.replay).before.append ?_
    intro op seen
    obtain ⟨event, mem, rfl⟩ := List.mem_map.mp seen
    exact zero_avoids apart.zero run.complete.1 event mem
  | parse run => exact (apart.wrapper.avoids run.replay).before.append (parse_before apart.helper run.safe)
  | load _ run =>
    refine (apart.wrapper.avoids run.call).before.append ?_
    intro op seen
    obtain ⟨event, mem, rfl⟩ := List.mem_map.mp seen
    obtain ⟨⟨site, found, _, exec⟩, _⟩ := run.granted event mem
    have test : instructionSites.all (fun r => decide (0 < r.2.len)) = true := by decide +kernel
    have positive : 0 < site.2.len := of_decide_eq_true (List.all_eq_true.mp test _ found)
    have granted : a.executable event.1 := by simpa [loadGrants] using (exec 0 positive).2
    change event.1 ≠ stop
    exact fun eq => apart.helper (eq ▸ granted)
  | @copy t u e src dst n events run =>
    refine (apart.wrapper.avoids run.call).before.append ?_
    intro op seen
    obtain ⟨event, mem, rfl⟩ := List.mem_map.mp seen
    exact copy_avoids (apart.copy e) run.run.1 event mem
  | header run =>
    refine (apart.wrapper.avoids run.call).before.append ?_
    intro op seen
    obtain ⟨event, mem, rfl⟩ := List.mem_map.mp seen
    obtain ⟨positive, exec, _⟩ := run.grants event mem
    have granted : a.executable event.ip := by simpa [headerGrants] using (exec 0 positive).2
    change event.ip ≠ stop
    exact fun eq => apart.helper (eq ▸ granted)
  | hash run => exact (apart.wrapper.avoids run.call).before.append (apart.hash_avoids run.run).before
  | point run =>
    exact ((apart.wrapper.avoids (run.setup.append run.call)).append
      (apart.point.avoids run.execution.path)).before
  | verify run =>
    exact ((apart.wrapper.avoids (run.setup.append run.call)).append
      (apart.verify.avoids run.run.path)).before
  | trans _ _ first last => exact first.append last

end Discv5.ENRDecode.X86_64
