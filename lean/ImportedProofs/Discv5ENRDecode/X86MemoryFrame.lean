import ImportedProofs.Discv5ENRDecode.X86ExecutionAccess
import ImportedProofs.Discv5ENRDecode.X86DecoderResult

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

theorem Execution.stable (d : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (path : Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t left u) :
    Stable a t u := by
  induction path with
  | parent run => exact run.keeps_unwritable
  | clear run => exact run.stable d.scan.mapping.toClearRights
  | parse run => exact run.stable d.write
  | load _ run =>
    intro q fixed
    rw [run.memory]
    exact run.call.keeps_unwritable q fixed
  | copy run => exact run.stable
  | header run => exact run.stable d.auth.buffer d.scan.small
  | hash run => exact run.stable
  | point run => exact run.stable d.auth.point.write
  | verify run => exact run.stable d.auth.verify
  | trans _ _ first last => exact first.trans last

theorem DecoderEntry.framed (d : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire) :
    ∃ out, DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s out instructionBudget ∧ Finished s out wire ∧ Stable a s out := by
  by_cases enough : 10240 ≤ scratchCapacity s
  · by_cases small : 0 < wire.size ∧ wire.size ≤ 300
    · obtain ⟨out, path, done⟩ := d.execute
      obtain ⟨_, run, _⟩ := path.observe
      exact ⟨out, path, done, run.stable (d.context enough small)⟩
    · have h := d.count enough
      obtain ⟨bad, t, _, _, out, clear, steps, traceEq, returned, status, _⟩ := h.reject_length enough (by omega)
      exact ⟨out, .relax (.trans (.clear clear) (.parent steps)) (by unfold instructionBudget; omega), .invalid returned status enough bad,
        (clear.stable h.toClearRights).trans steps.1.keeps_unwritable⟩
  · have short := Nat.lt_of_not_ge enough
    obtain ⟨_, out, path, smallEq, returned, status, unchanged⟩ := d.gate.small short
    have result : reference (scratchCapacity s) wire = .bufferTooSmall := by
      unfold reference referenceUsing
      rw [if_pos short]
    refine ⟨out, .relax (.parent path) (by unfold instructionBudget; omega), ⟨⟨_, returned⟩, ?_, ?_, fun _ => unchanged⟩, path.1.keeps_unwritable⟩
    · rw [result]; exact status
    · rw [result]; intro _ h; contradiction

structure SerialResult (outer : BorrowScope) (s out : Cpu) (wire : ByteArray) (obs : List Observation) : Prop where
  finished : Finished s out wire
  platform : platformState out = platformState s
  bounded : obs.length ≤ instructionBudget
  safe : Safe outer obs
  preserved : ∀ p, ¬outer.exclusive p → out.mem.read p = s.mem.read p

theorem DecoderEntry.serial (d : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (g : DecoderGrants outer a pointAuth verifyAuth) (df : s.flags.df = false) :
    ∃ out obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s obs out ∧
      SerialResult outer s out wire obs := by
  obtain ⟨out, path, done, stable⟩ := d.framed
  obtain ⟨obs, run, bound⟩ := path.observe
  exact ⟨out, obs, run, done, path.platform df, bound, run.safe g,
    fun p fixed => stable p (fun write => fixed (g.caller.write p write))⟩

end Discv5.ENRDecode.X86_64
