import ImportedProofs.Discv5ENRDecode.X86ImageTransfer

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

def authenticationBudget : Nat :=
  Discv5.Imported.Secp256k1Decompress.X86_64.maxSteps +
  Discv5.Imported.Secp256k1Verify.X86_64.acceptedBound + 130000

def scanBudget := 1400000 + (authenticationBudget + 16)
def recordBudget := 230 + scanBudget
def instructionBudget := 3300 + (617000 + recordBudget)

/-- The concrete execution fragments before transferring them to the common scheduler. -/
inductive DecoderPath (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (extent off : Nat) (wire : ByteArray) :
    Cpu → Cpu → Nat → Prop
  | parent {t u seen fuel} (run : Limited fuel (family base layout) a t seen u) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u fuel
  | clear {t events} (run : Cleared base layout a s t events) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s t 3300
  | parse {t u len trace} (run : Parsed base layout a s t u extent off wire len trace) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u 617000
  | scan {t u fuel script} (run : ScanPath base layout a t u fuel script) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u fuel
  | auth {t u rows} (run : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u authenticationBudget
  | trans {t u v l r}
      (first : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u l)
      (last : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire u v r) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t v (l + r)
  | relax {t u l r} (path : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u l) (bound : l ≤ r) :
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u r

def scratchCapacity (s : Cpu) := (s.mem.readSize .q (s.regs.get .rsi)).toNat

def outcomeStatus : Outcome → Val
  | .bufferTooSmall => 1
  | .invalidRecord => 4
  | .checked _ => 0

structure Finished (s u : Cpu) (wire : ByteArray) : Prop where
  returned : ∃ body, Returned s body u
  status : u.regs.get .rax = outcomeStatus (reference (scratchCapacity s) wire)
  published : ∀ c, reference (scratchCapacity s) wire = .checked c →
    c.publish = .ok (readOctets u.mem (outputBase s) 3208)
  small : scratchCapacity s < 10240 → ∀ p, 48 ≤ (p - savedBase s).toNat → u.mem.read p = s.mem.read p

theorem Finished.invalid (r : Returned s t u) (status : u.regs.get .rax = 4)
    (enough : 10240 ≤ scratchCapacity s) (bad : reference (scratchCapacity s) wire = .invalidRecord) :
    Finished s u wire := by
  refine ⟨⟨_, r⟩, ?_, ?_, fun short => False.elim (Nat.not_lt.mpr enough short)⟩
  · rw [bad]; exact status
  · rw [bad]; intro _ h; contradiction

structure DecoderContext (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (extent off : Nat) (wire : ByteArray) : Prop where
  scan : ScanContext base layout a s extent off wire
  separate : ParseSeparation base layout s
  disjoint : ∀ i < 3208, OutsideParse base layout s (outputBase s + BitVec.ofNat 64 i)
  write : ∀ q, (parsePlace base layout s).stack.Contains q ∨ (tableRegion s).Contains q → a.writable q
  auth : AuthContext base layout a pointAuth verifyAuth sha keccak sw kw s off wire
  images : AuthImages base layout sha keccak sw kw s

/-- Only the branches using a buffer require the corresponding access. -/
structure DecoderEntry (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (extent off : Nat) (wire : ByteArray) : Prop where
  gate : EntryRights base layout a s
  count : 10240 ≤ scratchCapacity s → CountRights base layout a s wire
  context : 10240 ≤ scratchCapacity s → 0 < wire.size ∧ wire.size ≤ 300 →
    DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire

end Discv5.ENRDecode.X86_64
