import ImportedProofs.Discv5ENRDecode.X86Execution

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

theorem ScanPath.observe (p : ScanPath base layout a t u) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u := by
  induction p with
  | idle => exact ⟨_, .parent (.nil _)⟩
  | parent run => exact ⟨_, .parent run⟩
  | load site run => exact ⟨_, .load site run⟩
  | copy run => exact ⟨_, .copy run⟩
  | trans _ _ first last =>
    obtain ⟨_, l⟩ := first
    obtain ⟨_, r⟩ := last
    exact ⟨_, .trans l r⟩

theorem SignedPath.observe (p : SignedPath base layout a sha keccak sw kw s off wire rows t u) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u := by
  cases p with
  | run sig content digest =>
    exact ⟨_, .trans (.trans (.parent sig.setup) (.copy sig.call))
      (.trans (.trans (.parent content.setup) (.header content.header))
        (.trans (.trans (.parent content.suffix.setup) (.copy content.suffix.call))
          (.trans (.parent digest.setup) (.hash digest.call))))⟩

theorem AuthPath.observe (p : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u := by
  cases p with
  | invalid point => exact ⟨_, .trans (.point point.call) (.parent point.branch)⟩
  | checked point node verdict =>
    cases verdict with
    | run signed check last =>
      obtain ⟨_, path⟩ := signed.observe (extent := extent) (pointAuth := pointAuth) (verifyAuth := verifyAuth)
      exact ⟨_, .trans (.trans (.point point.call) (.parent point.branch))
        (.trans (.trans (.parent node.setup) (.hash node.call))
          (.trans path (.trans (.verify check) (.parent last))))⟩

theorem DecoderPath.observe (p : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u := by
  induction p with
  | parent run => exact ⟨_, .parent run⟩
  | clear run => exact ⟨_, .clear run⟩
  | parse run => exact ⟨_, .parse run⟩
  | scan run => exact run.observe
  | auth run => exact run.observe
  | trans _ _ first last =>
    obtain ⟨_, l⟩ := first
    obtain ⟨_, r⟩ := last
    exact ⟨_, .trans l r⟩

end Discv5.ENRDecode.X86_64
