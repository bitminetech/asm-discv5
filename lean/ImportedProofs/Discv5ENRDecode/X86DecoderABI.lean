import ImportedProofs.Discv5ENRDecode.X86Platform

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

theorem HashCall.platform {edge : Edge} {dst : Val}
    (run : HashCall base layout a edge sha keccak sw kw s t u ptr dst n ops) :
    platformState u = platformState t := run.run.abi.2.2.2.trans (parent_platform run.call)

theorem HeaderRun.platform {obs : List Discv5.RLPHeader.X86_64.Access}
    (run : HeaderRun base layout a s t u wire rows obs) : platformState u = platformState t := by
  have keep := congrArg platformState run.kept.symm
  rw [← parent_platform run.call]
  exact keep

theorem PointStep.platform
    (run : PointStep base layout a pointAuth s t u point ops) :
    platformState (pointTest u) = platformState t :=
  (parent_platform run.branch).trans ((parent_platform run.call.execution.path).trans
    (parent_platform (run.call.setup.append run.call.call)))

theorem SignedPath.platform (run : SignedPath base layout a sha keccak sw kw s off wire rows t u) :
    platformState u = platformState t := by
  cases run with
  | run sig header hash =>
    have first := sig.call.platform.trans (parent_platform sig.setup)
    have second := header.header.platform.trans (parent_platform header.setup)
    have third := header.suffix.call.platform.trans (parent_platform header.suffix.setup)
    have fourth := hash.call.platform.trans (parent_platform hash.setup)
    exact fourth.trans (third.trans (second.trans first))

theorem VerdictPath.platform (run : VerdictPath base layout a verifyAuth sha keccak sw kw s off wire rows t u) :
    platformState u = platformState t := by
  cases run with
  | run body check last _ _ _ _ =>
    have crypto := (parent_platform check.run.path).trans (parent_platform (check.setup.append check.call))
    exact (parent_platform last.1).trans (crypto.trans body.platform)

theorem AuthPath.platform (run : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u) :
    platformState u = platformState t := by
  cases run with
  | invalid start _ _ => exact start.platform
  | checked start middle final _ _ =>
    exact final.platform.trans ((middle.call.platform.trans (parent_platform middle.setup)).trans start.platform)

theorem DecoderPath.platform {fuel : Nat} (run : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u fuel)
    (df : t.flags.df = false) : platformState u = platformState t := by
  induction run with
  | relax _ _ ih => exact ih df
  | parent path => exact parent_platform path.1
  | clear path => exact path.platform
  | parse path => exact path.platform df
  | scan path => exact path.platform
  | auth path => exact path.platform
  | trans _ _ ih jh =>
    have prior := ih df
    exact (jh ((congrArg (fun z => z.2.2.2.2.2) prior).trans df)).trans prior

end Discv5.ENRDecode.X86_64
