import ImportedProofs.Discv5ENRDecode.X86DecoderABI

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

inductive Observation
  | scalar (op : Event)
  | clear (op : Discv5.Zero.X86_64.Observation)
  | load (start : Val) (op : Discv5.LoadBE.X86_64.Access)
  | copy (op : Discv5.Copy.X86_64.Observation)
  | parse (op : Rlp.Baseline.Event)
  | header (op : Discv5.RLPHeader.X86_64.Access)

def Observation.pc : Observation → Val
  | .scalar op => op.1
  | .clear op => op.fetch
  | .load _ op => op.1
  | .copy op => op.fetch
  | .parse op => op.pc
  | .header op => op.ip

def inBytes (start : Val) (width : Nat) (p : Val) : Prop :=
  ∃ j < width, p = start + BitVec.ofNat 64 j

def readsAt (read : Option (Val × Nat)) (p : Val) : Prop :=
  ∃ addr width, read = some (addr, width) ∧ inBytes addr width p

def plainAccess (r w : Val → Prop) : AccessEvent :=
  ⟨r, w, fun _ => False, fun _ => False⟩

def loadFetched (start ip p : Val) : Prop :=
  ∃ site ∈ Discv5.LoadBE.X86_64.instructionSites,
    ip = start + BitVec.ofNat 64 site.1 ∧ inBytes ip site.2.len p

def Observation.access : Observation → AccessEvent
  | .scalar op => ReportedAccess op.1 op.2.1 op.2.2
  | .clear op => plainAccess (fun p => inBytes op.fetch op.width p ∨ readsAt op.read p)
      (fun p => op.write = some p)
  | .copy op => plainAccess (fun p => inBytes op.fetch op.width p ∨ readsAt op.read p)
      (fun p => op.write = some p)
  | .load start op => plainAccess (fun p => loadFetched start op.1 p ∨ readsAt op.2 p)
      (fun _ => False)
  | .parse op => plainAccess (fun p => p ∈ op.fetched ∨ p ∈ op.reads) (fun p => p ∈ op.writes)
  | .header op => plainAccess (fun p => inBytes op.ip op.width p ∨
      ∃ addr, op.read = some addr ∧ inBytes addr 8 p)
      (fun p => ∃ byte, op.write = some (p, byte))

def Safe (outer : BorrowScope) (obs : List Observation) :=
  ∀ op ∈ obs, CallAccess outer op.access

theorem Safe.append {l r : List Observation} (first : Safe outer l) (last : Safe outer r) :
    Safe outer (l ++ r) := by
  intro op member
  exact (List.mem_append.mp member).elim (first op) (last op)

theorem linked_safe {image : Type} {f : Crypto.X86_64.Linked.Family image}
    (grant : ScopedAuthority outer a) (run : LinkedReplay f a t ops u) :
    Safe outer (ops.map Observation.scalar) := by
  induction run with
  | nil => intro _ h; contradiction
  | @step t u r instr events data live fetch form seen access _ ih =>
    intro op member
    rcases List.mem_cons.mp member with rfl | tail
    · refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
      · intro p hit
        rcases hit with code | ⟨b, mem, read, atByte⟩
        · exact grant.exec p (access.1 p code).2
        · have ok := (access.2 b mem p atByte).2
          rw [read, if_neg (by decide)] at ok
          exact grant.read p ok
      · rintro p ⟨b, mem, write, atByte⟩
        have ok := (access.2 b mem p atByte).2
        rw [write, if_pos rfl] at ok
        exact grant.write p ok
    · exact ih op tail

end Discv5.ENRDecode.X86_64
