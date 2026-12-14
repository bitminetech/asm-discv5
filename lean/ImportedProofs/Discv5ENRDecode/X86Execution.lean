import ImportedProofs.Discv5ENRDecode.X86LoadAccess
import ImportedProofs.Discv5ENRDecode.X86HelperAccess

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

/-- Each helper segment starts with the actual caller instructions through its call.
    The trace retains every callee instruction with the observation of its native model. -/
inductive Execution (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (extent off : Nat) (wire : ByteArray) :
    Cpu → List Observation → Cpu → Prop
  | parent {t u ops} (path : LinkedReplay (family base layout) a t ops u) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t (ops.map Observation.scalar) u
  | clear {t events} (path : Cleared base layout a s t events) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s
        ((clearPrefixTrace layout s).map Observation.scalar ++ events.map Observation.clear) t
  | parse {t u len trace} (path : Parsed base layout a s t u extent off wire len trace) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((parseTrace layout t).map Observation.scalar ++ trace.map Observation.parse) u
  | load {t u e n loads} (site : IsLoad e) (path : Loaded base layout a e t u n loads) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((edgeTrace e layout t).map Observation.scalar ++
          loads.map (Observation.load (e.enter layout base t).rip)) u
  | copy {t u e src dst n copy} (path : Copied base layout a e t u src dst n copy) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((edgeTrace e layout t).map Observation.scalar ++ copy.map Observation.copy) u
  | header {t u rows obs} (path : HeaderRun base layout a s t u wire rows obs) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((edgeTrace .header layout t).map Observation.scalar ++ obs.map Observation.header) u
  | hash {t u e ptr dst n ops} (path : HashCall base layout a e sha keccak sw kw s t u ptr dst n ops) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((edgeTrace e layout t).map Observation.scalar ++
          (allEvents (hashBase base) sha keccak (e.enter layout base t) n ops).map Observation.scalar) u
  | point {t u key ops} (path : PointCall base layout a pointAuth s t u key ops) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((parentTrace Block.at929.ops t ++ edgeTrace .decompress layout (pointSetup t) ++ ops).map Observation.scalar) u
  | verify {t u ops} (path : VerifyStep base layout a verifyAuth s t u ops) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
        ((parentTrace Block.at1111.ops t ++ edgeTrace .verify layout (verifySetup t) ++ ops).map Observation.scalar) u
  | trans {t u v left right}
      (first : Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t left u)
      (last : Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire u right v) :
      Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t (left ++ right) v

end Discv5.ENRDecode.X86_64
