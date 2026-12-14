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

open Crypto.X86_64 (Event platformState)
variable {ops : List Event}

theorem parent_platform {image : Type} {f : Crypto.X86_64.Linked.Family image}
    (path : LinkedReplay f a t ops u) : platformState u = platformState t := by
  induction path with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (f.platform form _ live)

theorem Cleared.platform (run : Cleared base layout a s t events) : platformState t = platformState s := by
  have abi := X86_64.discv5_zero.equal.abi _ _ _ _ run.entry run.complete
  have saved := congrArg platformState abi.1
  rw [← parent_platform run.replay]
  exact saved

theorem Parsed.platform (p : Parsed base layout a s t u extent off wire len trace)
    (df : t.flags.df = false) : platformState u = platformState t := by
  have ambient := p.returned.2
  have caller := parent_platform p.replay
  refine Eq.trans ?_ caller
  have forward := p.returned.1.2.2.2.1
  have same := congrArg (fun z => z.2.2.2.2.2) caller
  unfold Discv5.RLPDecode.X86.ambient at ambient
  simp only [Prod.mk.injEq] at ambient
  exact Prod.ext ambient.1 (Prod.ext ambient.2.1 (Prod.ext ambient.2.2.1 (Prod.ext ambient.2.2.2.2
    (Prod.ext ambient.2.2.2.1 (forward.trans (same.trans df).symm)))))

theorem Copied.platform {e : Edge} {src dst : Val} {copy : List Discv5.Copy.X86_64.Observation}
    (run : Copied base layout a e t u src dst n copy) :
    platformState u = platformState t :=
  by
    have saved := congrArg platformState run.saved
    rw [← parent_platform run.call]
    exact saved

theorem ScanPath.platform {fuel : Nat} {script : List ScanEvent} (path : ScanPath base layout a t u fuel script) : platformState u = platformState t := by
  induction path with
  | idle => rfl
  | relax _ _ ih => exact ih
  | parent run => exact parent_platform run.1
  | load _ run =>
    have saved := congrArg platformState run.returns.ambient
    rw [← parent_platform run.call]
    exact saved
  | copy run => exact run.platform
  | trans _ _ ih ih' => exact ih'.trans ih

end Discv5.ENRDecode.X86_64
